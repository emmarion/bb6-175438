From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e481_width lin3e488_link lin3e492_cycle lin3e492_quick lin3e501_family lin3e501_sheet lin3s7_blk lin3e501_window lin3e501_affine lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sectionV h cut x : ends :=
 let w:= lowW x h in (firstn cut w,skipn cut w).
Definition child_family k i j d :=
 let h:=k+d in let M:=radix (S h) in
 let Y:=Z.to_N (cycle_res k i j (S h)) in
 let A:=((M-(2*Y+2) mod M) mod M)%N in
 let B:=((4*A+8) mod M)%N in
 let y:=sectionV h (d-1) (Y-1)%N in
 let a:=sectionV h (d-1) A in
 let b:=sectionV h (d-2) B in
 let l:=sectionV h (d-1) ((Y+3) mod M)%N in
 let z:=((5*Z.of_N (slopeV y)-slopeY k i j)/p4 (S h))%Z in
 pattern (k+4) h y a b l /\ matchesV k i j h y z.
Lemma lessV v m : (2*v+2<m)%N -> (v<m)%N.
Proof. lia. Qed.
Theorem child_family_sound k i j d ka :
 6<=k<=ka -> 2*S (ka+d)<=P0K ka -> child_family k i j d ->
 next_test_at ka i j d=true.
Proof.
 intros [K L] H F. unfold child_family in F.
 set (h:=k+d) in F. set (M:=radix (S h)) in F.
 set (Y:=Z.to_N (cycle_res k i j (S h))) in F.
 set (A:=((M-(2*Y+2) mod M) mod M)%N) in F.
 set (B:=((4*A+8) mod M)%N) in F.
 set (y:=sectionV h (d-1) (Y-1)%N) in F.
 set (a:=sectionV h (d-1) A) in F.
 set (b:=sectionV h (d-2) B) in F.
 set (l:=sectionV h (d-1) ((Y+3) mod M)%N) in F.
 destruct F as (P & E).
 set (n:=ka-k). assert (D:ka=n+k) by (clear - L n;unfold n;lia).
 pose proof P as (_ & _ & Q & _).
 pose proof (proj1 (lines_ok _ _ _ _ _ n Q)) as U.
 pose proof (family_res n _ _ _ _ _ _ E (lessV _ _ U)) as V.
 unfold next_test_at. rewrite <-compact_size by (clear - K L;lia).
 replace (ka+d) with (n+h) by (clear - D h;unfold h;lia).
 replace (ka+4) with (n+(k+4)) by (clear - D;lia).
 rewrite D at 2. rewrite V,N2Z.id.
 apply (window_family _ _ _ _ _ _ n _ P).
 - clear - H D h K. unfold child_size,PK,h. lia.
 - apply (proj2 (min_width ka (n+(k+4)) ltac:(clear - K L;lia))). clear - D. lia.
Qed.
