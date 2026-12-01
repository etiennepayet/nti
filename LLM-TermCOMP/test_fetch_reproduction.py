"""Installer error diagnostics; no network access or payload writes."""
import contextlib
import io
import ssl
import unittest
import urllib.error
from unittest.mock import patch
import fetch_reproduction as F


class InstallerDiagnosticsTests(unittest.TestCase):
    def failure(self, error, *, offline=False):
        output = io.StringIO()
        argv = ['fetch_reproduction.py'] + (['--archive', 'missing.tar.gz'] if offline else [])
        target = 'install' if offline else 'urllib.request.urlopen'
        with patch('sys.argv', argv), patch.object(F, 'install', side_effect=error) if offline else patch(target, side_effect=error):
            with contextlib.redirect_stderr(output), self.assertRaises(SystemExit) as result:
                F.main()
        self.assertEqual(result.exception.code, 1)
        return output.getvalue()

    def test_wrapped_certificate_error(self):
        text = self.failure(urllib.error.URLError(ssl.SSLCertVerificationError(1, 'certificate verify failed')))
        self.assertIn('trusted CA certificates', text)
        self.assertIn('does not mean the release is unpublished', text)
        self.assertIn('Do not disable TLS', text)

    def test_direct_certificate_error(self):
        self.assertIn('trusted CA certificates', self.failure(ssl.SSLCertVerificationError(1, 'verify failed')))

    def test_http_404(self):
        text = self.failure(urllib.error.HTTPError('https://example.test', 404, 'Not Found', {}, None))
        self.assertIn('HTTP 404', text)
        self.assertNotIn('trusted CA', text)

    def test_other_network_failure(self):
        self.assertIn('network connection', self.failure(urllib.error.URLError('DNS lookup failed')))

    def test_integrity_failure_is_not_release_failure(self):
        text = self.failure(ValueError('Archive SHA-256 mismatch'))
        self.assertIn('integrity error', text)
        self.assertNotIn('unpublished', text)

    def test_offline_error_does_not_suggest_download_failure(self):
        text = self.failure(FileNotFoundError('missing archive'), offline=True)
        self.assertIn('file path', text)
        self.assertNotIn('Download failed', text)
        self.assertNotIn('--archive PATH', text)


if __name__ == '__main__':
    unittest.main()
