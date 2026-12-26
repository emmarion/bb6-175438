From L3 Require lin3e267_class lin3e35_kap lin3e38_lvl lin3e39_ncfz lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e267_class lin3e40_w4 lin3e39_ncfz lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition width ka z := ka+9+2*z.
Definition higher ka a b w z :=
 match z with
 | 0 => d4K ka a b w
 | 1 => d5K ka (ka+11) (ka+12) 3
 | _ => let h:=width ka z in descriptor ka (S z) ucb3 h h (S h) 3
 end.
Definition needs ka z :=
 let h:=width ka z in
 2*S h<=PbK ka /\ h<=PL ka 2 /\ windows ka (S z) ucb3 h.
Definition covered ka n := forall z, 2<=z<n -> needs ka z.
Local Opaque PL lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT windows.
Theorem higher_ok ka a b w z :
 3<=ka -> (2<=z -> needs ka z) -> LvD (higher ka a b w z).
Proof.
 intros K H. destruct z as [|[|z]].
 - exact (lvg4_K ka K).
 - exact (fifth_ok ka _ _ _ K).
 - destruct (H ltac:(lia)) as (U & L & W).
   exact (valid_descriptor ka _ _ _ _ _ _ K U L
     (lin3e40_x.clsX_D _ (or_introl eq_refl)) W).
Qed.
Local Opaque descriptor.
Theorem higher_adjacent ka a b w z :
 3<=ka -> (2<=S z -> needs ka (S z)) ->
 ChD (higher ka a b w z) (higher ka a b w (S z)).
Proof.
 intros K H. destruct z as [|[|z]].
 - apply ch45_K. exact K.
 - exact (next_descriptor ka 2 lin3e40_x.ucf3A (ka+11) (ka+11) (ka+12) 3
    ucb3 (width ka 2) (width ka 2) (S (width ka 2)) 3 K (proj1 (H (le_n _)))).
 - exact (next_descriptor ka (S (S (S z))) ucb3 (width ka (S (S z)))
     (width ka (S (S z))) (S (width ka (S (S z)))) 3
     ucb3 (width ka (S (S (S z)))) (width ka (S (S (S z))))
     (S (width ka (S (S (S z))))) 3 K (proj1 (H ltac:(lia)))).
Qed.
Lemma higher_size ka a b w z :
 dP (higher ka a b w z)=PL ka (3+z).
Proof. destruct z as [|[|z]];reflexivity. Qed.
