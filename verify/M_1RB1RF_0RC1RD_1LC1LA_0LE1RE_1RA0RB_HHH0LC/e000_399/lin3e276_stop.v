From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_enter lin3e229_hit lin3e237_value lin3e257_gate lin3e257_budget lin3e273_local lin3e276_trail lin3e232_odd lin3e233_middle lin3e246_phase lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e276_enter lin3e232_high lin3e38_lvk lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition short_input P x g gf :=
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) /\
 2*thirdGap P gf<p4 (S (Pnx P)).
Lemma measured_short P x g gf s m :
 (5<=P)%nat -> short_input P x g gf ->
 0<=hitValue P x (Z.of_N g) -> 0<=thirdGap P gf ->
 measured_child P x g s m ->
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 middle q (atOdd q s G) /\ Z.of_N G<psi (FO q tE) s.
Proof.
 intros J (D & W) C U (_ & E & _) q G.
 unfold price3,pc3 in E.
 pose proof (high_region P _ J D) as T.
 pose proof (high_ceiling P _ C) as V.
 rewrite <- E in T,V. fold q in T,V,W,E.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as X. rewrite <-p4_eq in X.
 unfold middle,atOdd,G. rewrite Z2N.id by lia. rewrite fourS.
 clear - T V W Q X U. lia.
Qed.
Definition stops_above P r row x g gf :=
 forall s n Y, (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P (rsOf row) r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+ dst /\
 stoppedOdd (S (Pnx P)) (den Rt 0inf) dst
    (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)).
Theorem short_carry d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> LvD d -> InvLd d row -> Firstd d r rs ->
 payable d r (brief row) -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J D H F B A s n Y S0 R.
 destruct (paid_child d r rs G g gf s n Y D H F B S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct (proj2 B) as ((C & _) & V & _).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
