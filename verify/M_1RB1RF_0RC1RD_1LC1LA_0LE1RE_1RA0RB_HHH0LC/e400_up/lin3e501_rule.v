From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e492_quick lin3e501_link lin3e501_test lin3e497_range.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition family_gate k i j d :=
 6<=k /\ d<=9 /\ (forall a, 6<=a<k -> next_test_at a i j d=true) /\
 child_family k i j d.
Theorem family_gate_sound k i j d ka :
 6<=ka -> family_gate k i j d ->
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K (B & D & Low & High).
 assert (R:2*S (ka+d)<=P0K ka).
 { clear - K D. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia. }
 split;[exact R|]. destruct (le_dec k ka) as [H|H].
 - exact (child_family_sound k i j d ka (conj B H) R High).
 - apply Low. clear - K H. lia.
Qed.
Definition first_width r := match r with 0=>6 | 1=>9 | _=>7 end.
Definition first_cut r := match r with 0=>38 | 1=>56 | _=>77 end.
Theorem first_families r : r<=2 ->
 family_gate (first_cut r) (12+8*r) (3+2*r) (first_width r).
Proof.
 destruct r as [|[|[|r]]];intro H;[ | | |lia].
 - change (family_gate 38 12 3 6). split;[lia|]. split;[lia|]. exact (conj short_tests family12).
 - change (family_gate 56 20 5 9). split;[lia|]. split;[lia|]. exact (conj early_window family20).
 - change (family_gate 77 28 7 7). split;[lia|]. split;[lia|]. split;[|exact family28].
   intros a K. pose proof before28 as F. rewrite forallb_forall in F. apply F. apply in_seq. lia.
Qed.
Theorem first_tests ka r : 6<=ka -> r<=2 ->
 2*S (ka+first_width r)<=P0K ka /\ next_test_at ka (12+8*r) (3+2*r) (first_width r)=true.
Proof. intros K R. exact (family_gate_sound _ _ _ _ _ K (first_families r R)). Qed.
