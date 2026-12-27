(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e222_to_e364_carry e229_to_e549_four
 e232_to_e493_land e26_to_e485_digits e27_to_e28_merge e354_to_e490_anchor e481_to_e597_fixed e482_to_e492_rem e482_to_e492_test e83_to_e89_tokj
 e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e488_parts.
Import lin3e35_kap lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e482_bill lin3e482_price lin3e484_place lin3e484_both
 lin3e485_same lin3e93_sweep.
Definition part8 ka :=
 -5*(-18*pK ka-30)+4*(320*uK ka+103+Yq ka 8 2)
   -45*Z.of_nat (PK ka)-220.
Local Opaque Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e223_place.upperP.
Lemma price_eight ka w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*charge_at ka 8=part8 ka+p4 w*z.
Proof.
 intros K W. assert (B:2*Z.of_nat w<=pK ka) by (unfold pK;lia).
 destruct (factor2 w (4*pK ka+9) ltac:(lia)) as [x X].
 destruct (factor2 w (pK ka+3) ltac:(lia)) as [y Y].
 destruct (factor2 w (3*pK ka+7) ltac:(lia)) as [h H].
 destruct (factor2 w (2*pK ka+5) ltac:(lia)) as [l L].
 destruct (factor2 w (pK ka+2) ltac:(lia)) as [d D].
 destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [b F].
 pose proof (lin3e17_law.LpN_Z (PK ka)) as G. rewrite F in G.
 set (i:=8%nat) in *.
 assert (A:0<=4*Z.of_nat i-6-8*Z.of_nat (2-2)) by (unfold i;lia).
 destruct (Yq_form ka i 2 ltac:(lia) A) as (z & Z0 & _).
 pose proof (tok_div3 ka K i 2 ltac:(lia) A) as R.
 unfold charge_at,part8. fold i. cbv zeta.
 rewrite (KR_val ka K) in R |- *. rewrite (tokJ_5 _ _ _ _ Z0) in R.
 unfold Bq,KRv in R. cbv zeta in R. rewrite X,Y,H,L,D in R.
 unfold KRv. rewrite X,Z0.
 exists (-5*x+20*(x+3*y-(5*z+2)*(15*h+3*l-d))+40*b).
 revert R G. generalize (p4 w) (uK ka) (pK ka) (Z.of_nat (PK ka)) (remT ka i 2) (Z.of_N (lin3b1_jump.LpN (PK ka))).
 clear. intros q1 q2 q3 q4 q5 q6 R G. ring_simplify in R. ring_simplify. lia.
Local Opaque lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow
 lin3e92_inv.remT.
Qed.
Local Transparent Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e223_place.upperP lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK
 lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow lin3e92_inv.remT.
Definition part6 ka := 5*(-18*pK ka-30)+30-(320*uK ka+103+Yq ka 6 2).
Lemma gap_six ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*Z.of_nat (gap_at_six ka)=part6 ka+p4 w*z.
Proof.
 intros K W. assert (B:2*Z.of_nat w<=pK ka) by (unfold pK;lia).
 destruct (factor2 w (4*pK ka+9) ltac:(lia)) as [x X].
 destruct (factor2 w (pK ka+3) ltac:(lia)) as [y Y].
 destruct (factor2 w (3*pK ka+7) ltac:(lia)) as [h H].
 destruct (factor2 w (2*pK ka+5) ltac:(lia)) as [l L].
 destruct (factor2 w (pK ka+2) ltac:(lia)) as [d D].
 destruct (rem_amount ka 6 K ltac:(lia)) as (R & U & _).
 destruct (Yq_form ka 6 2 ltac:(lia) ltac:(lia)) as (z & Z0 & _).
 unfold gap_at_six,part6. rewrite Z2Nat.id by lia.
 rewrite (KR_val ka ltac:(lia)),(tokJ_5 _ _ _ _ Z0) in R.
 unfold Bq,KRv in R. cbv zeta in R. rewrite X,Y,H,L,D in R.
 rewrite Z0.
 exists (5*x-5*(x+3*y-(5*z+2)*(15*h+3*l-d))).
 revert R. generalize (p4 w) (uK ka) (pK ka) (remT ka 6 2).
 clear. intros q1 q2 q3 q4 R. ring_simplify in R. ring_simplify. lia.
Qed.
Lemma normalize ka :
 90*Z.of_nat (PK ka)+104+part8 ka-
 (part6 ka+45*Z.of_nat (PK ka)+109)-90*Z.of_nat (PK ka)-105=
 34574126285075+11922112513600*p4 ka.
Proof.
 unfold part8,part6,Yq,cqK. rewrite !p2_pow,p4_eq.
 change (1021^Z.of_nat (2-2)) with 1.
 change (2^(4*Z.of_nat 8-6-8*Z.of_nat (2-2))) with 67108864.
 change (2^(4*Z.of_nat 6-6-8*Z.of_nat (2-2))) with 262144.
 unfold uK,PK,pK. lia.
Qed.
End lin3e488_parts.

Module lin3e488_res.
Import lin3e35_kap lin3e481_mod lin3e482_bill lin3e485_same lin3e488_parts lin3e482_checkwin lin3e485_clock lin3e487_gap lin3e220_choice
 lin3e222_guard lin3e364_value lin3e93_sweep.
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
End lin3e488_res.

Module lin3e488_link.
Import lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e482_checkwin lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fits_digits ka : 6<=ka -> 2*S (ka+5)<=P0K ka.
Proof.
 intro H. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Lemma compact_size ka : 6<=ka ->
 N.of_nat (child_size ka)=Z.to_N (92*((p4 ka-1)/3)+24).
Proof.
 intro K. pose proof (size_eq ka ltac:(lia)).
 pose proof (lK_Z ka ltac:(lia)). rewrite p4_eq in *. lia.
Qed.
Theorem compact_window ka j : 6<=ka -> 2*S j<=P0K ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 winC (child_size ka) (ka+4) j 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S j))=arith_test ka j.
Proof.
 intros K J W A. pose proof (child_residue ka (S j) K J W) as T.
 unfold arith_test. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try (clear - A;lia);apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S j)). rewrite N2Z.id. reflexivity.
Qed.
Lemma early_tests ka : 6<=ka<20 -> arith_test ka (ka+5)=true.
Proof.
 intros L.
 assert (H:forallb (fun k=>arith_test k (k+5)) (seq 6 14)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in H. apply H. apply in_seq. lia.
Qed.
End lin3e488_link.
