From L3 Require lin3e261_birth lin3e41_tow lin3e42_fast lin3e550_first lin3e568_cut lin3e568_lead lin3e570_row lin3e582_route lin3e584_plan lin3e584_row lin3e597_cut lin3e616_small lin3e619_guard lin3e619_short lin3e622_first lin3e622_formula lin3e622_link lin3e622_scan.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e616_small lin3e619_guard lin3e619_short lin3e570_row lin3e582_route.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice lin3e570_ready.childClock profile amount lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e622_first lin3e622_scan lin3e622_formula lin3e622_link lin3e261_birth.
Theorem initial_accepts k : 7<=k -> admtsHit k.
Proof.
 intro K. destruct (lt_dec k 128) as [U|U];[exact (short_digits _ K U)|].
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x ltac:(lia) X);lia).
 pose proof (proj1 (first_three k K)) as L.
 pose proof (link_next k 0 21 3 _ (start_link k x y K X Y) L ltac:(lia)) as A.
 pose proof (proj1 (child_hit k K)) as B.
 unfold admtsHit,rootHit in *. rewrite (first_prices _ _ (young_ok k K)) in B |- *.
 exact (adjacent_admts k x y 1 0 _ ltac:(lia) X Z0 ltac:(lia) A ltac:(change (128<=k);lia) B).
Qed.
Theorem armed_child k u :
 let d:=profile k 1 in let r:=amount k 1 in let g:=rowIn d r in
 7<=k -> seedRoom d u -> armed d u (g 0) (g 1) (g 2) (rowPrice d r 2).
Proof.
 intros d r g K Seed.
 pose proof (first_three k K) as (_ & _ & _ & F).
 destruct (scan_second d r F) as (A & B & Scan & Z0).
 assert (R:RegA (dP d)) by exact (regA_PL k 5 ltac:(lia)).
 refine (conj R (conj Seed (conj A (conj B (conj Scan (conj Z0 _)))))).
 apply (proj1 (pair_route d _ _ _ R A B)). apply accepted_route.
 - rewrite (pair_hit d _ _ _ R A B). exact (child_hit _ K).
 - rewrite (pair_hit d _ _ _ R A B). exact (initial_accepts _ K).
Qed.
