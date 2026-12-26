From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e368_regular lin3e407_stack lin3e473_tower lin3e607_joinv lin3e607_parent lin3e607_stack lin3e607_train lin3e91_chain lin3i14_e476_step lin3i14_e602_seed lin3i14_e606_gate lin3i14_e607_seed lin3r_rules.
From Coq Require Import Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e91_chain lin3e221_loop lin3e368_regular lin3e407_stack lin3e607_parent lin3i14_e606_gate lin3e473_tower lin3i14_e476_step lin3i14_e602_seed lin3e607_stack lin3e607_joinv lin3e607_train lin3i14_e607_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 right_at.
Theorem marked_opening n bare q gd rho src :
 lin3i14_e606_gate.LevelInv n bare q gd rho src ->
 exists f j c,f<=gd /\ f mod 4=rho /\ src -[tm]->+ c /\ measuredSeed n bare q f j c.
Proof.
 intros (N & _ & (_ & Fit & _) & Room & Start & _ & ->).
 assert (K:6<=level n) by (unfold level;lia).
 destruct (enough_depth _ _ Fit) as (B & T).
 destruct (budget_start _ _ B) as (A & F).
 pose proof (initial_parent (S n) (Fb1R (S n)) gd (right_at bare q) _
   (Z.of_nat gd,(Z.of_nat gd mod 4)%Z) src A Room (conj (Z.le_refl _) eq_refl) Start) as P.
 assert (M:1<=S n) by lia.
 pose proof (regular_four_more_tag _ _ _ _ _ _ M P) as U.
 pose proof (regular_stack_law_tag _ _ _ _ _ _ M F U) as S0.
 pose proof (preserve_odd (S n) _ _ _ _ _ K S0) as O.
 pose proof (preserve_saved (S n) _ _ _ _ _ K B O) as V.
 pose proof (preserve_join n _ _ _ _ _ K V) as J.
 pose proof (preserve_return n _ _ _ _ _ K T J) as E.
 destruct (tag_seed n src bare q _ K E) as (f & j & c & L & R).
 exists f,j,c. destruct L as [U1 V1]. split;[exact (proj2 (Nat2Z.inj_le _ _) U1)|].
 split;[|exact R]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. exact V1.
Qed.
