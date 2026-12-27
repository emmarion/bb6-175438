From L3 Require Import c0_to_c0_closure c3_to_d28_climb e12_to_e17_bval e17_to_e19_step e22_aend_to_aend e27_to_e28_merge e39_to_w08_pow
 e774_to_e775_short.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3s7_blk lin3e15_psi lin3e17_abs.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e774_ready.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition through h M n w G :=
 exists u W, NF u /\ W=(u++repCA (h-1))++[pB;pDp;pB] /\
 okG W /\ length W=(M+n)%nat /\ (1<=idx W)%N /\
 Ev W=absT (Ev w+scale (S M)) G (dtsN n) /\
 forall l c rr, exists b,
 (N.of_nat b+cellsW W+1=N.of_nat c+cellsW w+absQ G (dtsN n))%N /\
 cfgR l c (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr) -[tm]->*
 cfgR l b (reg false W) (tc t1 *> [S0]^^2 *> rr).
Theorem switch_tail p h x t n M w G :
 good p h x -> clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G<0 -> through h M n w G.
Proof.
 intros Good C E L K Len I H Neg.
 pose proof (far_enough _ _ _ _ _ _ (proj1 Good) C L (proj2 Neg)) as Gap.
 pose proof (proj1 C) as Tot.
 assert (Big:(2<=M)%nat) by (pose proof (proj1 (proj1 Good));lia).
 assert (Room:aim w G<= -(5*Z.of_nat M+8)) by (unfold marginSize in Gap;lia).
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (lower_tail p h x t n M _ (proj1 Good) (proj1 (proj2 Good)) (ready_slope _ _ _ (proj2 (proj2 (proj2 Good)))) C E L Neg) as (Pos & CL0 & u & Nu & Form).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (N0:(1<=n)%nat) by (pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia).
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (absF_CL n M _ W g (Ev W) N0 H6 A CL0) as Run.
 set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|r];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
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
