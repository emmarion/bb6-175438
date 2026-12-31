(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up e33_to_e108_tow
 e39_to_w48_pow e53_to_e231_rear b2_to_s3_walk.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e558_action.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e525_tick lin3e526_child.
(* A prepared row gives the child its balance. Its return
   tape is fixed before we know the child's turn or suffix. *)
Inductive carries : nat -> Z -> list lev -> Z -> list lev -> (list lev->list lev) -> Prop :=
| prepared d r rs g gf t :
   let P:=dP d in
   readyRow d r rs g gf ->
   carries P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) (further P (lastPaid P r rs) g gf) t
     (fun w=>lvOf P (visitSlot P r rs (sixGap P) (Some g) (Some gf))::w).
End lin3e558_action.

Module lin3e673_carry.
(* the walk of the parent, from the child of its row and the walk above the child *)
Import lin3e230_cost lin3e257_div lin3r_round lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e280_gap lin3e525_tick lin3e526_child
 lin3e103_asc lin3e558_action.
Local Open Scope nat_scope.
Local Opaque token thirdGap bigToken.
Definition walks P v z R w T :=
 forall X G,AscW P X v G z R (Z.to_N X) w T.
Theorem parent_walk {P r s x t B R w T} :
 carries P r s x t B -> walks (Pnx P) x t R w T -> walks P r s R (B w) T.
Proof.
 intros [d r0 rs g gf z P0 Row] Child X Y s0 n S0 E B0 l.
 destruct (ready_child d r0 rs g gf s0 n Y Row S0 ltac:(fold P0;lia)) as (Bs & u & m & e & Labels & Ge & M & J & Path).
 specialize (Child (Z.of_N (bigToken u m)) (childGap P0 gf e) u m (proj1 M) eq_refl ltac:(fold P0 in J;lia)). rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs))) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P0) z R)) _). unfold Walk in Run |- *. rewrite btoks_app,lin3w_wipe.ls_append. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|]. rewrite gapsR_app,Gap,<-E,N2Z.id,(returned_token _ _ _ _ _ _ M).
   exact (restore_row _ _ _ _ _ _ (Z.to_N (token P0 (lastPaid P0 r0 rs) g)) (runsZ (Pnx P0) w T) Labels).
Qed.
(* The parent passes on every request of its child. *)
Lemma carry_exit {P r s x t B Stop next} :
 carries P r s x t B -> lin3e529_install.exits (Pnx P) x t Stop next -> lin3e529_install.exits P r s Stop (fun v=>B (next v)).
Proof. intros [d r0 rs g gf z P0 Row] H Rt. exact (lin3e529_install.row_leads d r0 rs g gf _ Rt _ _ Row (H Rt)). Qed.
(* A plain ascent is a walk on every unchanged suffix. *)
Lemma parent_up {P r s x t B w} :
 carries P r s x t B -> goesUp (Pnx P) x t w -> goesUp P r s (B w).
Proof.
 intros Frame V X s0 n Y S0 E A R.
 exact (parent_walk (R:=R) (T:=R) (w:=w) Frame (fun X G=>ascV_W _ _ _ _ _ _ (V X) G R) X Y s0 n S0 E A).
Qed.
End lin3e673_carry.
