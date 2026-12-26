From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3c9_glue lin3e41_tow lin3e103_asc lin3e230_cost lin3e257_div.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque token thirdGap bigToken.
From L3 Require Import lin3e570_row lin3e530_ledger lin3e594_prefix lin3e664_prefix lin3e665_align lin3e695_turn lin3e768_pass lin3e769_ready lin3e774_inside lin3e774_entry.
Local Open Scope nat_scope.
Theorem train_parent d r u z g gf R v T :
 let P:=dP d in let x:=rowPrice d r u in let h:=u/2 in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 walks (Pnx P) (further P x g gf) [] R v T ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,Some gf)] R
   ((passGaps d r (S u) h++[backGap P x g],None,None)::v) T.
Proof.
 intros P x h V Long Dig Pres Band Hg Check U Child X Y s n S0 E B l F.
 assert (Er:(Z.of_N Y-Z.of_N (lin3e9_unit.bOf (S P) s)=rowIn d r u)%Z) by (rewrite B;fold P;ring).
 destruct (train_entry d r u z g gf s n Y V Long Dig Pres Band Hg Check U S0 Er)
   as (Bs & j & m & Labels & Ge & M & Path).
 pose proof (proj1 M) as J.
 assert (A:(Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (lin3e9_unit.bOf (S (Pnx P)) j)=further P x g gf)%Z).
 { unfold further. rewrite Z2N.id by exact U. rewrite (measured_bill P x _ _ _ M). reflexivity. }
 specialize (Child (Z.of_N (bigToken j m)) (Z.to_N (thirdGap P gf)) j m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & W & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l R) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact W|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay.
   change (Z.of_N (bigToken j m)=token P x g) in Pay.
   unfold backGap. rewrite <-Pay,N2Z.id.
   pose proof (restore_row _ _ _ _ _ _ (bigToken j m) (runsZ (Pnx P) v T) Labels) as Eq.
   unfold lin3e280_gap.restored,rowList,rowIn in Eq.
   rewrite drop_ledger in Eq by (pose proof (proj1 (proj2 (proj1 V)));pose proof (Nat.Div0.mul_div_le u 2);lia).
   exact Eq.
Qed.
