From BusyCoq Require TM.
From L3 Require lin3e703_balance lin3e704_size lin3e0_fastphi lin3e17_law lin3e92_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e222_child lin3e222_pair lin3e448_cross lin3e699_pin lin3e222_guard lin3e220_choice lin3e702_fund lin3e703_open lin3e703_carry lin3e35_kap lin3e213_train lin3e38_cyc lin3e713_pol lin3e713_cap lin3e224_balance lin3e37_lean lin3e224_guard lin3e38_sz lin3e38_l1c lin3e27_law lin3e93_sweep lin3e713_outer lin3v04_base lin3e701_range lin3xs8_carry lin3xs8_full lin3e36_yz lin3e35_hcr lin3e26_step lin3e32_scal.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8: ascent, price ceiling and exact gap of the full fourth merge for every crossing ratio above 75/11.  Not a statement that the machine never halts. *)
Lemma enough_gap6 A p x og d :
 1000000<=A -> 0<=p<=A -> x<=6*A -> og<=1024*(A*A) ->
 0<=d+(4*(2*(p+1)+2)+8) ->
 let F:=1024*(A*A) in
 let CD:=22*F^2-120*(2*p+3+3)*(F+1)-127 in
 let M:=3*((128*A+1)*x+og-3-d)+2*F+12*(2*p+3)+55 in
 CD-30*F*d+5*M+60<=15*(64*(65536*A^4)).
Proof.
 intros H P X B D F C M.
 assert (AA:A<=A*A) by nia.
 assert (L:(128*A+1)*x<=(128*A+1)*(6*A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (G:M<=8000*(A*A)) by (unfold M,F;nia).
 assert (V:0<=F) by (unfold F;lia).
 assert (W:C<=22*F^2) by (unfold C;nia).
 assert (U:-30*F*d<=30*F*F).
 { replace (-30*F*d) with (30*F*(-d)) by ring. apply Z.mul_le_mono_nonneg_l;unfold F;lia. }
 assert (Y:A*A<=F*F) by (unfold F;nia).
 replace (15*(64*(65536*A^4))) with (60*(F*F)) by (unfold F;ring).
 nia.
Qed.
Lemma input_delta_w k i t :
 (3<=k)%nat -> carryWide k i t ->
 0<=deltaIn k (remT k i (2+t))+PE8K k.
Proof.
 intros K [H [Y _]].
 destruct (base_rem k i t K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap k i t K T U) as W. unfold cycleGap in W.
 unfold childTest in Y. rewrite W,B,C,D in Y. exact Y.
Qed.
Theorem full_ascend k i t l r g :
 (3<=k)%nat -> mergeFull k i t -> p4 (upperP k)<=2*Z.of_nat (afterChild k g) ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 0<signedM k (i+6) (2+y) w /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G Data w y.
 pose proof (proj2 (full_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (lin3e702_fund.fourth_length k i t K A) as W.
 assert (O:ccUK k<=Z.of_nat g).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. lia. }
 destruct (base_merge k (i+6) y K V Data ltac:(change (2+y)%nat with (2+S (S t))%nat;exact D)
   l w (olderGap k g r) W) as (u & x & P1 & P2 & P3 & _ & R1).
 destruct (carry_wide_equations k (i+6) (2+y) w u x g l (blocks k (i+6) y) r K W
   (conj P1 (conj P2 P3)) C O) as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
Theorem full_ceiling k i t :
 (3<=k)%nat -> mergeFull k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (full_input k i t K H) as C.
 pose proof (input_delta_w _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & F). unfold deficit in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap6.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
Lemma child_rem_nonneg ka i t : (3<=ka)%nat -> baseGates ka i t -> 0<=remT ka (i+6) (S (S (2+t))).
Proof.
 intros K H. pose proof (base_rem _ _ _ K H) as (_ & _ & D). cbv zeta in D. rewrite D.
 destruct H as (((_ & C) & V & _) & _).
 assert (E:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i (2+t) ltac:(lia) E C) as (U & _).
 pose proof (hcr0_K ka K) as Cr. unfold childR,placeR,fullR. lia.
Qed.
Theorem full_cap k i t s m :
 (3<=k)%nat -> mergeFull k i t -> carryData k i t s m ->
 (L6K k<=bigToken s m-2)%N /\ Z.of_N (bigToken s m-2)<=64*p4 (upperP k).
Proof.
 intros K H C. pose proof (full_input k i t K H) as G.
 pose proof (full_ceiling k i t K H) as X. cbv zeta in X.
 pose proof (child_rem_nonneg _ _ _ K (proj1 G)) as R0.
 pose proof (token_floor _ _ _ _ _ _ K R0 (proj2 G) C) as F.
 pose proof (token_value _ _ _ _ _ _ C) as V.
 destruct (base_child _ _ _ K (proj1 G)) as (P & M). rewrite P,M in V.
 split.
 - rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z (PK k)) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia. pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
 - assert (Q:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia). pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
Qed.
