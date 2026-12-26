From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3c9_glue lin3e41_tow lin3e103_asc lin3e230_cost lin3e257_gate lin3e257_div.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e582_child lin3e661_stack lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque token thirdGap further bigToken.
Theorem parent_walk d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child X Y s n S0 E B l F.
 destruct (route_child d r rs G g gf s n Y H S0 ltac:(fold P;lia))
   as (Bs & u & m & Labels & Ge & M & Path).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [J A].
 pose proof (proj2 (proj2 (proj1 H))) as L.
 change (x=outR d r (length rs)) in L.
 change (Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=
   further P (outR d r (length rs)) g gf)%Z in A.
 rewrite <-L in A.
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. rewrite <-L in Pay.
   change (Z.of_N (bigToken u m)=token P x g) in Pay.
   unfold afterCarry. fold x. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
Theorem stack_walk depth P r z C a w paid R post T :
 repaid depth P r z C a w paid ->
 walks C a w R post T -> walks P r z R (paid++post) T.
Proof.
 intro H. induction H as [P r z|depth d r rs G g gf z C a w paid P x Ready H IH].
 - exact (fun X=>X).
 - intro Y. exact (parent_walk _ _ _ _ _ _ _ _ _ _ Ready (IH Y)).
Qed.
