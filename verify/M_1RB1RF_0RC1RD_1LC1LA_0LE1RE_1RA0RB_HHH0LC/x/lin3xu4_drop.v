From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From L3 Require Import lin3r20_jumpc lin3e15_psi lin3e17_abs lin3e17_ddj lin3e17_law lin3e19_step lin3e22_climb lin3e22_aend lin3e28_crit lin3r14_win.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e17_val lin3e19_can lin3e28_merge lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue lin3e17_abs lin3e22_climb lin3e28_crit lin3e28_cert lin3e28_merge lin3e772_stage lin3e772_res lin3e774_prefix lin3e774_clock lin3e774_land lin3e774_tail lin3e774_path lin3e774_switch lin3e775_short lin3e775_end lin3e35_hcr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
From L3 Require Import lin3v04_land lin3e774_path.
From L3 Require lin3w45_switch.
Local Notation marginSize := lin3e774_residue.marginSize.
(* lin3xu4_merge: THE SHORTER CHILD AT PAIR TWO for 352 X < 15 A <= 472 X (X = 4^PK, A = the merge's deficit), one theorem, no inner edge.
   Before: lin3w59_switch.base_switchWX from 421, lin3xh4_merge.base_shortD to 412.  run_shortE closes 412..421: between 412 and 420 the fresh child lands once more before it goes under,
   so the first aim is >= 0 there and switch_firstE (first aim < 0) does not apply; the tape is the same. *)
Lemma through_complete h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> complete h n M (Z.to_N (aim w G+scale (S M))) -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos (CL0 & u & Nu & Form).
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (absF_CL n M _ W g (Ev W) N0 H6 A CL0) as Run.
 set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|j];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb M W g _ _ _ false 0inf 0 0inf Big Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb M W g _ _ _ false l (3*N.to_nat (lowering M w)+c)%nat rr Big Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct n;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
(* lin3e777_clock.shiftable for the entry residue of the pair-two contact (goodE in place of good) *)
Definition shiftE p h x := (2<=h /\ h<p /\ 3<=p)%nat /\ digits p h x /\ (0<=x -> goodE p h x) /\ goodE p h (x+scale (S p)).
Lemma land_low p h x t n M T : goodE p h x -> clock p x t n T -> M=(p+t)%nat -> (3<=p)%nat -> 0<=T<scale (S M) ->
 exists W, Land M T W.
Proof.
 intros Good C E P3 [D U]. pose proof Good as [(Size & Dig) [X [A [B En]]]].
 pose proof (clock_left p h _ _ _ _ (conj Size Dig) C D) as J.
 destruct C as [P [Def R]].
 destruct t as [|t].
 - change (T=x) in R. subst T. rewrite Nat.add_0_r in E. subst M.
   assert (N0:n=p) by lia. subst n. change (scale 0) with 1 in Def.
   assert (S64:64<=scale p) by (change 64 with (scale 3);unfold scale;apply Z.pow_le_mono_r;lia).
   destruct (entry_land p (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 A)))) ltac:(
     apply N2Z.inj_lt;rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia;fold (scale (S p));
     rewrite scaleS;change (Z.of_N 4) with 4;lia) En) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok p x _ ltac:(lia) F).
 - destruct R as (m & L & Y).
   set (M0:=(S p+S t)%nat).
   assert (U0:T<scale (S M0)).
   { assert (scale (S M)<=scale (S M0)) by (unfold scale;apply Z.pow_le_mono_r;unfold M0;lia). lia. }
   assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M0)).
   { exact (slope_later p h (S t) n M0 (Z.to_N T) _ (Z.to_N m) A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P eq_refl X D U0 L Y)). }
   assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (lin3e775_short.short_word M0 M _ ltac:(unfold M0;lia) (proj2 F))) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem run_shortE p h x : shiftE p h x ->
 forall n t M w G, clock p x t n (aim w G) -> M=(p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 8*scale n<=15*(aim w G+scale (S M)) -> aim w G<scale (S M) ->
 through h M n w G.
Proof.
 intros (Size & Dig & Good & Good2).
 induction n as [|n IH];intros t M w G C E L K Len I H B U;[lia|].
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap.
   pose proof (proj1 C) as Tot. pose proof (scale_pos (S n)) as Sp. pose proof (proj1 Dig) as Sz.
   assert (Room:aim w G<= -(5*Z.of_nat M+8)) by (unfold marginSize in Gap;lia).
   assert (Pos:0<=aim w G+scale (S M)) by lia.
   destruct Good2 as (_ & X2 & Sl & _ & En).
   destruct t as [|t].
   + rewrite Nat.add_0_r in E. subst M.
     destruct C as (P0 & Df & R). change (aim w G=x) in R. change (scale 0) with 1 in Df.
     assert (N0:S n=p) by lia. rewrite N0 in *.
     rewrite <-R in Sl,En,X2,Dig.
     refine (lin3w45_switch.switch_firstE p h w G Dig ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Neg K _ I H X2 Sl En B _);[lia|].
     unfold marginSize in Gap. lia.
   + destruct C as (P0 & Df & (m & J & V)).
     apply through_complete;[lia|lia|exact K|exact Len|exact I|exact H|exact Room|exact Pos|].
     refine (narrow_laterE p h _ (S t) (S n) M _ m X2 Sl P0 ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
     assert (D:scale (S M)=scale (S t)*scale (S p)) by (rewrite <-scale_add;f_equal;lia).
     rewrite D. clear - V. nia.
 - assert (A:0<=aim w G) by lia.
   assert (X:0<=x).
   { destruct C as [_ [_ R]]. destruct t.
     - change (aim w G=x) in R. lia.
     - destruct R as (m & P & V). pose proof (scale_pos (S (S n))). rewrite (scaleS (S (S n))) in V.
       destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
   destruct (land_low p h x t (S n) M _ (Good X) C E ltac:(lia) (conj A U)) as [Z Hit].
   assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w G Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _ _).
   + rewrite Y. exact (next_clock _ _ _ _ _ C).
   + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
   + rewrite Y,(scaleS (S M)). pose proof (scale_pos (S n)). lia.
Qed.
