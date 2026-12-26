From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e481_mod lin3e482_bill lin3e485_same lin3e488_parts lin3e482_checkwin lin3e485_clock lin3e487_gap lin3e220_choice lin3e222_guard lin3e364_value lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition child_res ka w :=
 (-adjust w*(34574126285075+11922112513600*p4 ka)) mod p4 w.
Definition arith_test ka j :=
 wquick (Z.to_N (92*((p4 ka-1)/3)+24)) (ka+4) j 0 (Z.to_N (child_res ka (S j))).
Lemma child_parts ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (4100<=reserve10 ka)%nat ->
 exists z,15*childTest ka 10 3 (reserve10 ka)=
   34574126285075+11922112513600*p4 ka+p4 w*z.
Proof.
 intros K W M. assert (H:(3<=ka)%nat) by lia.
 destruct (bill_part ka 10 3 w H ltac:(unfold PK;lia)) as [a A].
 destruct (price_eight ka w H W) as [b B].
 destruct (gap_six ka w K W) as [c C].
 pose proof (train_ledger (PK ka) (gap_at_six ka) ltac:(unfold PK;lia) (kap_K ka H)) as T.
 cbv zeta in T.
 match type of T with context [p4 _*?y] =>
   destruct (drop_term (PK ka) w y ltac:(unfold PK;lia)) as (j & E);rewrite E in T end.
 pose proof (child_short ka 10 3 (reserve10 ka) H) as D. unfold signedM in D.
 rewrite (reserve_formula ka K) in M,D |- *.
 exists (a+b-c-j). rewrite <-normalize.
 replace (p4 w*(a+b-c-j)) with (p4 w*a+p4 w*b-p4 w*c-p4 w*j) by ring.
 lia.
Qed.
Lemma residue15 w y a z : 15*y=a+p4 w*z ->
 y mod p4 w=(-adjust w*a) mod p4 w.
Proof.
 intro E. replace a with (15*y-p4 w*z) by lia.
 replace (-adjust w*(15*y-p4 w*z)) with (y+(adjust w*z-y*p4 w)*p4 w).
 - rewrite Z.mod_add by (rewrite p4_eq;apply Z.pow_nonzero;lia). reflexivity.
 - replace (-adjust w*(15*y-p4 w*z)) with (-(15*adjust w)*y+adjust w*z*p4 w) by ring.
   rewrite adjust_ok. ring.
Qed.
Theorem child_residue ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 (4100<=reserve10 ka)%nat ->
 childTest ka 10 3 (reserve10 ka) mod p4 w=child_res ka w.
Proof.
 intros K W M. destruct (child_parts ka w K W M) as (z & Z).
 exact (residue15 _ _ _ z Z).
Qed.
