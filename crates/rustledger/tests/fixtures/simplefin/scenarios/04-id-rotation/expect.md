Same transaction re-served days later under a new id, every other field
identical (Capital One, bridge-issues #28). Importing snapshot-2 after snapshot-1 must
flag a likely duplicate (fuzzy match), never silently add a second copy and never
silently drop it.
