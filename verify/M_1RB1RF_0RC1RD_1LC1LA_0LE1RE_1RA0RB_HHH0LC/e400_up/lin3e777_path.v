From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3e15_psi lin3e17_abs lin3e17_val lin3e22_climb lin3e28_merge lin3e35_hcr lin3e774_clock lin3e774_path lin3e774_residue lin3e774_switch lin3e774_tail lin3e777_clock lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_tail lin3e35_hcr.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e774_path lin3e777_clock.
Local Open Scope Z_scope.
Theorem switch_short p h x r t n M w G :
 shiftable p h x r -> clock p x t n (aim w G) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 8*scale n<=15*(aim w G+scale (S M)) -> aim w G<0 -> through h M n w G.
Proof.
 intros Good C E L K Len I H Bnd Neg.
 pose proof (proj1 Good) as Size. pose proof (proj1 (proj2 Good)) as Dig.
 pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap.
 pose proof (proj1 C) as Tot.
 assert (Room:aim w G<= -(5*Z.of_nat M+8)) by (unfold marginSize in Gap;lia).
 assert (Big:(2<=M)%nat) by lia.
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (lower_narrow p h x r t n M _ Good C E L Bnd Neg) as (Pos & CL0 & u & Nu & Form).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (N0:(1<=n)%nat) by lia.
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
Theorem run_short p h x r :
 shiftable p h x r ->
 forall n t M w G, clock p x t n (aim w G) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 8*scale n<=15*(aim w G+scale (S M)) -> aim w G<scale (S M) ->
 through h M n w G.
Proof.
 intros Good. pose proof (proj1 Good) as Size.
 pose proof (proj1 (proj2 Good)) as Dig.
 induction n as [|n IH];intros t M w G C E L K Len I H B U;[lia|].
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - exact (switch_short _ _ _ _ _ _ _ _ _ Good C E L K Len I H B Neg).
 - assert (A:0<=aim w G) by lia.
     destruct (land_narrow p h x t (S n) M _ Dig (proj1 (proj2 (proj2 Good))) C
        ltac:(lia) (conj A U)) as [Z Hit].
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
