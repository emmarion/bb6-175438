(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit
 e237_to_xx0_contact e27_to_e38_up e33_to_e108_tow e39_to_w48_pow e53_to_e231_rear e9_to_e16_pi.
From L3 Require lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e558_action.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e230_cost lin3e525_tick lin3e526_scan lin3e526_child
 lin3e257_budget lin3e258_forecast lin3e280_gap lin3e281_clear.
Export lin3e540_visit.
(* A prepared row presents its forecast to the child. Its return
   tape is fixed before we know the child's turn or suffix. *)
Inductive carries : nat -> Z -> list lev -> Z -> list lev -> (list lev->list lev) -> Prop :=
| prepared d r rs G g gf t :
   let P:=dP d in let s:lst:=(rs,G,Some g,Some gf) in
   readyRow d r rs G g gf ->
   carries P r (lvOf P s::t) (forecast d r (brief s)) t
     (fun w=>lvOf P (empty_row d r s (coin d r s))::w).

Lemma carry_row d r rs g gf t :
 let P:=dP d in let x:=lastPaid P r rs in
 scanned d r rs -> (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 carries P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) (further P x g gf) t
   (fun w=>lvOf P (afterCarry P r rs g)::w).
Proof.
 intros P x Scan Big Price Gap. unfold afterCarry. fold x. unfold x,P in Price |- *.
 rewrite (proj2 (proj2 Scan)) in Price |- *.
 exact (prepared d r rs _ g gf t (conj Scan (conj (conj eq_refl Big) (conj Price Gap)))).
Qed.
End lin3e558_action.

Module lin3e673_carry.
(* the walk of the parent, from the child of its row and the walk above the child *)
Import lin3r_rules lin3b1_jump lin3e11_inv lin3e276_trail lin3c9_glue lin3e41_tow lin3e230_cost lin3e257_gate lin3e257_div lin3r_round lin3e9_unit lin3e9_inv
 lin3e9_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e526_child lin3e103_asc lin3e558_action.
Local Open Scope nat_scope.
Local Opaque token thirdGap bigToken.
Definition walks P v z R w T :=
 forall X G,AscW P X v G z R (Z.to_N X) w T.
Lemma parent_from P r Gs rs g gf x z R w T : (0<=thirdGap P gf)%Z ->
 (forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z -> childOf P x g gf Gs (left_labels P rs r) s n Y) ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r ((Gs,Some g,Some gf)::z) R ((gapsOf P (removelast (newL P r rs))++[(Z.to_N (token P x g)-2)%N],None,None)::w) T.
Proof.
 intros U H Child X Y s n S0 E B l.
 destruct (H s n Y S0 ltac:(lia)) as (Bs & u & m & Labels & Ge & M & Path). pose proof (proj1 M) as J.
 assert (A:(Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=further P x g gf)%Z).
 { unfold further. rewrite Z2N.id by exact U. rewrite (measured_bill P x _ _ _ M). reflexivity. }
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)). rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs))) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _). unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|]. rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. change (Z.of_N (bigToken u m)=token P x g) in Pay. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
Theorem parent_walk {P r s x t B R w T} :
 carries P r s x t B -> walks (Pnx P) x t R w T -> walks P r s R (B w) T.
Proof.
 intros Frame Child. destruct Frame as [d r rs G g gf t P s H].
 exact (parent_from P r _ rs g gf (outR d r (length rs)) t R w T (proj2 (proj2 (proj2 H)))
   (fun s n Y S0 E=>route_child d r rs G g gf s n Y H S0 E) Child).
Qed.
(* A plain ascent is a walk on every unchanged suffix. *)
Lemma parent_up {P r s x t B w} :
 carries P r s x t B -> goesUp (Pnx P) x t w -> goesUp P r s (B w).
Proof.
 intros Frame V X s0 n Y S0 E A R.
 exact (parent_walk (R:=R) (T:=R) (w:=w) Frame (fun X G=>ascV_W _ _ _ _ _ _ (V X) G R) X Y s0 n S0 E A).
Qed.
End lin3e673_carry.
