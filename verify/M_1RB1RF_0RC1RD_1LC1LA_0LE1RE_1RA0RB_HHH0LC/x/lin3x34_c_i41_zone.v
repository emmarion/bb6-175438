From L3 Require lin3e41_tow lin3e551_read lin3e570_slots lin3i41_tenf lin3i41_zone lin3x17_row lin3x34_c_i41_prices.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation tenFields := lin3i41_tenf.tenFields.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i41_zone.
Theorem pair_row f W x U K (R:lin3x17_row.rowRect f W x U K)
 (Hres:forall y:Z, ((dlam f*y+dkap f) mod 4=3)%Z) (HP4:dP f mod 4=0) r0 w :
 x 0=r0 -> 9<=U -> 4<=K -> lin3e551_read.visible w=tenFields f r0 -> pairRow f r0 w.
Proof.
 intros <- HU HK V.
 pose proof (lin3x34_c_i41_prices.kept_token f W x U K R Hres HP4 3 ltac:(lia) ltac:(change ((3+3)/2) with 3;lia)) as Tk.
 pose proof (lin3x34_c_i41_prices.guard_pair f W x U K R Hres HP4 _ 7 Tk ltac:(lia) ltac:(lia) ltac:(change (9/2) with 4;exact HK)) as GP.
 cbv zeta in GP. destruct GP as (A & B & C & D & E).
 unfold pairRow. cbv zeta. unfold lin3e570_slots.feeAt,lin3e570_slots.savedAt.
 split;[exact V|]. split;[exact HP4|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact E|]. split;[exact Tk|].
 exact (lin3x34_c_i41_prices.rect_fit f W x U K R Hres HP4 10 ltac:(lia) ltac:(change (10/2) with 5;lia)).
Qed.
