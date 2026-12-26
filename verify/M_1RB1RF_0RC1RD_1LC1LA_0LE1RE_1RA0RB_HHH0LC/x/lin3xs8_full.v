From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e35_cst lin3e17_law lin3e42_fast lin3e38_lvk lin3e703_balance lin3e704_size lin3xs8_cert.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
From L3 Require Import lin3r19_jump lin3t_round lin3e34_tr.
From L3 Require Import lin3e115_p10 lin3e222_pair lin3e702_fund lin3e701_range lin3e223_place lin3e213_contact lin3e35_kap lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e702_merge lin3e703_carry lin3e703_open lin3e703_bound lin3e37_lean lin3e92_inv lin3e94_reg lin3e83_law lin3e92_crossz lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal lin3e224_balance lin3e713_pol lin3e713_cap lin3e713_outer lin3e38_sz lin3e38_l1c lin3e224_guard lin3e213_train lin3e214_end lin3e223_token lin3e223_place lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_rear lin3e703_balance lin3e221_blocks lin3e221_full lin3e701_range lin3v04_base lin3e448_cross lin3e699_pin lin3e93_sweep lin3e9_unit.
From L3 Require Import lin3xs8_carry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8: the full fourth merge whose merged register climbs over the older word, for every crossing ratio above 75/11.  Not a statement that the machine never halts. *)
Definition mergeFull k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ 15*deficit k (i+6) (2+S (S t))<=352*4^Z.of_nat (PK k).
Lemma full_input k i t : (3<=k)%nat -> mergeFull k i t -> carryWide k i t.
Proof. intros K ((A & B & C & _) & V & D). exact (edge_gates k i t K (conj A (conj B C)) D). Qed.
Lemma token_value ka i j w s m : childNumbers ka i j w s m ->
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof. intros (S1 & E & M). unfold psi in E. unfold bigToken. clear - E M. lia. Qed.
Lemma token_floor ka i j w s m : (3<=ka)%nat -> 0<=remT ka i j ->
 childWide ka i j w -> childNumbers ka i j w s m ->
 9*4^Z.of_nat (PK ka)+20<=Z.of_N (bigToken s m).
Proof.
 intros K X0 (_ & B & _) N. pose proof (token_value _ _ _ _ _ _ N) as V. clear N.
 pose proof (merge_gain_floor ka K) as Og. pose proof (regP ka K) as R.
 pose proof (lin3e38_sz.A_big _ R) as Ab. pose proof (lin3e38_sz.n_A _ R) as Nb.
 unfold childPsi15,CD in V. fold (childWidth ka) in V. unfold childMass3,gainM in V. unfold childTest in B. unfold psiIn in V.
 unfold FF in V.
 assert (E1:4^Z.of_nat (2*S (PK ka)+2)=256*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { replace (Z.of_nat (2*S (PK ka)+2)) with (4+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 assert (E2:4^Z.of_nat (childWidth ka+2)=1024*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { unfold childWidth. replace (Z.of_nat (2*PK ka+3+2)) with (5+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 rewrite E1 in B. change (lin3e16_child.FF (2*PK ka+3)) with (4^Z.of_nat (childWidth ka+2)) in V. rewrite !E2 in V. replace (Z.of_nat (childWidth ka)) with (2*Z.of_nat (PK ka)+3) in V by (unfold childWidth;lia).
 replace (Z.of_nat (2*PK ka+3)) with (2*Z.of_nat (PK ka)+3) in V by lia.
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by lia.
 assert (Gx:0<=(128*4^Z.of_nat (PK ka)+1)*remT ka i j) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Ed:forall g o, g+o-3-(AvK ka*remT ka i j+PEK ka)+(Z.of_nat w-4)=g+o-3-(AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4))) by (intros;ring).
 rewrite Ed in V. clear Ed.
 revert V B Ab Nb Og Gx. generalize ((128*4^Z.of_nat (PK ka)+1)*remT ka i j) as gx.
 generalize (AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)) as D. 
 generalize (OGK ka) as og.
 generalize (Z.of_N (bigToken s m)) as X. generalize (4^Z.of_nat (PK ka)) as A. generalize (Z.of_nat (PK ka)) as n.
 clear. intros n A X og D gx V B Ab Nb Og Gx.
 assert (Q:1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 set (a:=256*(A*A)) in *. assert (Ea:1024*(A*A)=4*a) by (unfold a;ring). rewrite Ea in V. 
 set (Y:=D+(4*(2*n+4)+8)) in *.
 assert (Dy:D=Y-(4*(2*n+4)+8)) by (unfold Y;ring).
 assert (Py:a*(15*Y)<=a*(44*a-1)) by (apply Z.mul_le_mono_nonneg_l;unfold a in *;lia).
 replace (a*(15*Y)) with (15*(a*Y)) in Py by ring. replace (a*(44*a-1)) with (44*(a*a)-a) in Py by ring.
 rewrite Dy in V. clear Dy. clearbody Y.
 assert (V2:15*(X-6)=352*(a*a)-120*(a*Y)-120*(2*n+3)-367-120+5*(3*(gx+og-3-Y+4*(2*n+4)+8)+8*a+12*(2*n+3)+55)) by (rewrite V;ring).
 clear V. unfold a in *. lia.
Qed.
