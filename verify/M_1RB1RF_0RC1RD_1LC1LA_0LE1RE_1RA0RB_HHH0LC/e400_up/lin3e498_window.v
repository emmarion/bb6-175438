From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e495_res lin3e498_cross lin3e498_num lin3e38_win lin3e498_range lin3e498_late.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem choose_high ka :
 6<=ka -> let h:=ka+extra ka in
 highWindow ka h (ka+5) (upper_res ka 12 1 (S h)).
Proof.
 intros K h. destruct (le_dec 45 ka) as [L|L].
 - assert (F:extra ka=5).
   { unfold extra. rewrite (proj2 (Nat.eqb_neq ka 16) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 13) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 20) ltac:(lia)),
     (proj2 (Nat.eqb_neq ka 24) ltac:(lia)). reflexivity. }
   unfold h. rewrite F. replace ka with (ka-45+45) by lia.
   replace (ka-45+45+5) with (ka-45+50) by lia. apply late_high.
 - apply (proj1 (high_numeric ka 12 1 h K
     ltac:(unfold h,upperP;pose proof (P2_ka ka ltac:(lia));pose proof (extra_limits ka);lia))).
   apply short_cases. lia.
Qed.
