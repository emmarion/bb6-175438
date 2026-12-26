From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e227_start lin3e476_step lin3e506_start lin3e540_entry lin3i14_e540_touch lin3e550_first lin3e558_chain lin3e559_bill lin3e560_gap lin3e572_real lin3e583_depth lin3i14_e595_depth lin3e595_handoff lin3i14_e595_handoff lin3e595_return lin3i14_e595_return lin3i14_e602_drive lin3e91_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition measuredSeed n bare u f j c :=
 let k:=level n in lin3e506_start.reserve k j /\
 measured n (Fb1R (S n)) bare u f 0 true (firstHeight k) (zStart k j) c.
Theorem seed_origin n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 7<=k -> jump_at k+3<=i -> measuredSeed n bare u f j c ->
 openingFour k j /\ strongPrice (jump_at k) (firstToken k j) /\
 exists x,firstPrice k x /\ routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k i K B (Seed & M & R & Eq & Free).
 assert (F:stage n (Fb1R (S n)) i 0 true (firstHeight k) (zStart k j) c).
 { exists R. split;[|exact Free]. exists f,bare,u. exact (conj eq_refl (conj M Eq)). }
 pose proof (regular_priced n _ i j c K B Seed F) as Y.
 pose proof (regular_opening n j K Seed) as O.
 split;[exact O|]. split;[exact Y|].
 destruct (regular_prefix k j K O (proj1 Y)) as (z & T & E).
 destruct (priced_call n _ i j 0 false (jump_at k) z c ltac:(lia) B O T F) as (dst & P & S0).
 destruct (first_price k ltac:(lia)) as (x & X & _).
 exists x. split;[exact X|].
 apply (regular_origin n i c j x K X Y).
 split;[exact (conj (proj1 Seed) (fun _=>Seed))|]. split;[exact (proj1 Y)|]. split;[exact O|].
 exists z. split;[exact T|]. split;[exact E|]. exists dst. exact (conj P S0).
Qed.
