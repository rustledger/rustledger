Account id contains a space (the public demo does this). Beancount links
cannot contain spaces: the feed link must use a sanitized/short per-account key, and
mapping via `simplefin-id: "Demo Savings"` on `open` must still work.
