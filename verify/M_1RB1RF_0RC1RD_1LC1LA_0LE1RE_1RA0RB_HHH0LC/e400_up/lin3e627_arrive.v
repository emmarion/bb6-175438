From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e582_child lin3e277_balance lin3e276_trail lin3e230_enter lin3e20_zone lin3e20_asc lin3e34_tr lin3e41_tow lin3e258_forecast lin3e9_unit lin3e230_cost.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive transfers : nat -> nat -> Z -> list lev -> nat -> Z -> list lev -> Prop :=
| here P r z : transfers 0 P r z P r z
| deeper depth d r rs G g gf z C a w :
 readyRow d r rs G g gf ->
 transfers depth (Pnx (dP d)) (forecast d r (length rs,G,Some g,Some gf)) z C a w ->
 transfers (S depth) (dP d) r (lvOf (dP d) (rs,G,Some g,Some gf)::z) C a w.
Inductive savedLeft : nat -> side -> side -> Prop :=
| beforeRows l : savedLeft 0 l l
| afterRow depth P rs r s n Bs l last :
 left_labels P rs r s n Bs -> ge2 Bs ->
 savedLeft depth (ls l (btoks Bs)) last ->
 savedLeft (S depth) l last.
Definition entering P r z R l c :=
 exists s n G, (s<=2*LpN (S P))%N /\ (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z /\
 c=upAt P l s n G (denZ P z R).
Theorem descend depth P r z C a w R l c :
 transfers depth P r z C a w -> entering P r z R l c ->
 exists y dst,savedLeft depth l y /\ c -[tm]->* dst /\ (0<depth -> c -[tm]->+ dst) /\ entering C a w R y dst.
Proof.
 intro A. revert l c. induction A as [P r z|depth d r rs G g gf z C a w H A IH];intros l c T.
 - exists l,c. split;[constructor|]. split;[apply evstep_refl|]. split;[lia|exact T].
 - destruct T as (s & n & Y & S0 & E & ->).
   destruct (route_child d r rs G g gf s n Y H S0 E) as (Bs & u & m & Labels & Ge & M & Path).
   destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [B D].
   specialize (Path l (runsZ (Pnx (dP d)) z R)).
   destruct (IH (ls l (btoks Bs)) (upAt (Pnx (dP d)) (ls l (btoks Bs)) u m
     (Z.to_N (thirdGap (dP d) gf)) (denZ (Pnx (dP d)) z R))
     (ex_intro _ u (ex_intro _ m (ex_intro _ _ (conj B (conj D eq_refl))))))
      as (y & dst & L & V & _ & F).
   exists y,dst. split;[exact (afterRow _ _ _ _ _ _ _ _ _ Labels Ge L)|].
   exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) V) (conj (fun _=>progress_evstep_trans _ _ _ _ Path V) F)).
Qed.
