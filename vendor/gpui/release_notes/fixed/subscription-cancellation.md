gpui: Cancelling a subscription whose callback owns another subscription no
longer panics. Callbacks cancelled during dispatch release their captures by
the end of dispatch, even if they already ran.
