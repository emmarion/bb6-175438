From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e259_shape lin3e228_free lin3e258_scale.
From Coq Require Import String.
From L3 Require Import lin3e287_single lin3e257_peak lin3e257_link.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque InvLd Firstd.
Lemma open_slot d s r :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 hasSpace s -> sizeTest d (r,brief s)<=dM d ->
 exists t, InvLd d t /\ Firstd d (scaleR d r) (rsOf t) /\ brief t=localNext d r (brief s).
Proof.
 intros D K H F A P.
 pose proof P as M. unfold sizeTest in M. cbn [snd fst] in M. rewrite marker_brief in M.
 pose proof (proj2 (scalar_room d s r D H F) M) as C.
 assert (T:TInv [d] [s]) by exact (conj H (conj I I)).
 destruct (after_tick d [] s [] r _ (conj D (conj I I)) T F
     (slot_tick _ _ _ _ _ A C)) as [X [y [t [E W]]]].
 injection E as <- <-.
 exists (slot d r s). exact (conj (proj1 X)
   (conj (scaled_first d s r _ D K H F W) (slot_next d s r D H F A))).
Qed.
