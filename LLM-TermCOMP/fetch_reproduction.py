"""Download (or install locally) the pinned reproduction data, without touching Git sources."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import ssl
import tarfile
import tempfile
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parent

def digest(stream):
    h = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b''):
        h.update(chunk)
    return h.hexdigest()

def install(archive, manifest):
    with archive.open('rb') as stream:
        if digest(stream) != manifest['archive_sha256']:
            raise ValueError('Archive SHA-256 mismatch; no files installed')
    expected = {entry['path']: entry for entry in manifest['files']}
    if len(expected) != len(manifest['files']):
        raise ValueError('Duplicate manifest paths')
    with tarfile.open(archive, 'r:gz') as bundle:
        members = bundle.getmembers()
        selected = {}
        for member in members:
            name = PurePosixPath(member.name)
            if (not member.isfile() or name.is_absolute() or '..' in name.parts
                    or not name.parts or name.parts[0] != 'LLM-TermCOMP'):
                raise ValueError(f'Unexpected archive member: {member.name}')
            relative = str(PurePosixPath(*name.parts[1:]))
            if relative not in expected or relative in selected:
                raise ValueError(f'Unexpected or duplicate path: {relative}')
            target = ROOT / relative
            if not target.resolve().is_relative_to(ROOT):
                raise ValueError(f'Path escapes artifact: {relative}')
            # Check all content and existing files before writing any payload.
            entry = expected[relative]
            with bundle.extractfile(member) as stream:
                if member.size != entry['bytes'] or digest(stream) != entry['sha256']:
                    raise ValueError(f'File hash/size mismatch: {relative}')
            if target.exists():
                if not target.is_file():
                    raise ValueError(f'Existing non-file at {relative}')
                with target.open('rb') as stream:
                    if digest(stream) != entry['sha256']:
                        raise ValueError(f'Existing file differs; preserve or move it first: {relative}')
            selected[relative] = member
        if set(selected) != set(expected):
            raise ValueError('Archive is missing manifest files')
        for relative, member in selected.items():
            target = ROOT / relative
            if target.exists():
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            # Exclusive creation avoids replacing an existing file.
            with bundle.extractfile(member) as source, target.open('xb') as output:
                shutil.copyfileobj(source, output)
    print(f"Verified and installed {len(expected)} files for {manifest['release_tag']}.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='Use a downloaded archive instead of accessing GitHub')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'reproduction-manifest.json').read_text())
    try:
        if args.archive:
            install(args.archive.expanduser().resolve(), manifest)
        else:
            with tempfile.TemporaryDirectory(prefix='llm-termcomp-') as folder:
                archive = Path(folder) / manifest['archive_name']
                request = urllib.request.Request(manifest['download_url'], headers={'User-Agent': 'LLM-TermCOMP-reproduction'})
                with urllib.request.urlopen(request, timeout=60) as response, archive.open('wb') as output:
                    shutil.copyfileobj(response, output)
                install(archive, manifest)
    except (OSError, ValueError, tarfile.TarError, urllib.error.URLError) as exc:
        reason = exc.reason if isinstance(exc, urllib.error.URLError) else exc
        if isinstance(reason, ssl.SSLCertVerificationError):
            hint = ('Python could not verify the HTTPS certificate. Check its trusted CA certificates; '
                    'this does not mean the release is unpublished.\n'
                    'See the README section "HTTPS certificate errors". Do not disable TLS verification.\n')
        elif isinstance(exc, urllib.error.HTTPError) and exc.code == 404:
            hint = ('GitHub returned HTTP 404. Check the release URL and archive availability.\n')
        elif isinstance(exc, urllib.error.URLError):
            hint = ('Download failed. Check your network connection, proxy settings and the release URL.\n')
        else:
            hint = 'Check the file path, permissions and integrity error above.\n'
        if not args.archive:
            hint += 'You can also download the archive in a browser and install it with --archive PATH.\n'
        parser.exit(1, f'Installation failed: {exc}\n{hint}')

if __name__ == '__main__':
    main()
