From L3 Require lin3e227_upper lin3e261_birth lin3e271_full lin3e34_tr lin3e41_cyc lin3e41_tow lin3e525_raw lin3e525_tick lin3e537_cross lin3e614_seed lin3e619_balance.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick lin3e537_cross lin3e261_birth lin3e614_seed lin3e34_tr lin3e41_cyc lin3e227_upper lin3e525_raw lin3e271_full.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' tollL.
From L3 Require Import lin3e619_balance.
Local Open Scope nat_scope.
Definition readyPair P x y u :=
 [lvOf P ([y],sixGap P,Some (train_cost P x y),Some (savedWord P x u))].
Lemma stock_merge d x u :
 seedRoom d u -> loneAdmission d x ->
 readyGap d ([],ownS (dP d) x [],None,Some (savedWord (dP d) x u)).
Proof.
 intros Seed ((D & U & L) & M).
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z x []
    (Z.to_N (u-tollL (dP d))) [] (paid_child d u Seed) L M)).
Qed.
Theorem arm_pair d x y u :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 Rise (dP d) y (merged (dP d) x u) (readyPair (dP d) x y u) /\
 (4100<=train_cost (dP d) x y)%N.
Proof.
 intros Seed A B. pose proof (stock_merge _ _ _ Seed A) as H.
 split.
 - exact (RisePlace d y [] (ownS (dP d) x []) (Some (savedWord (dP d) x u)) [] B H).
 - destruct B as (D & U & L).
   exact (proj2 (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z y [] (ownS (dP d) x [])
    (Some (savedWord (dP d) x u)) [] H L))).
Qed.
