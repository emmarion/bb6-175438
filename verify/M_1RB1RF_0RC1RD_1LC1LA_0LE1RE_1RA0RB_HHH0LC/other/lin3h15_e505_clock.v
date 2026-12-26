From L3 Require lin3e257_forget lin3e257_measured lin3e259_index lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e505_step.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_measured lin3e257_forget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e505_step.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Lemma next_ordinary ka Q v : ordinary Q v -> ordinary (S Q) (advance ka Q v).
Proof.
 intros [A B]. pose proof (markers_at (lowD ka 3) (due ka Q) v 1) as L.
 pose proof (phase_at (lowD ka 3) (due ka Q) v 1) as F.
 rewrite A,B,marker_add,Nat.add_1_r in L. rewrite A in F.
 unfold clockAt in F. rewrite Nat.add_mod_idemp_l,Nat.add_1_r in F by lia.
 exact (conj F L).
Qed.
End Line.
