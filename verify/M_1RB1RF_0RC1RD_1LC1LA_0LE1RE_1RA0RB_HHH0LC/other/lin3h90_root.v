From L3 Require lin3e257_measured lin3e530_ledger lin3e573_order lin3e594_prefix lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h70_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h15_e504_hist.
Import ListNotations.
From L3 Require Import lin3h15_base.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Lemma bottom_writesL (b:lin3h15_base.Line) k u m :
 6<=k -> 0<u -> lin3e594_prefix.saved (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) u m
   = @lin3h15_e504_class.writes b k u m.
Proof.
 intros K U. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3h15_e504_class.writes. apply map_ext. intro i.
 transitivity (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due b k 0) (u-1) i).
 { reflexivity. }
 rewrite lin3h70_root.bottom_priceL by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
