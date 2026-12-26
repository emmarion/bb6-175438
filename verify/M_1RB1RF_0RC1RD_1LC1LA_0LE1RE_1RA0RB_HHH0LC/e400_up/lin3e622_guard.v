From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e570_slots lin3e572_depth lin3e583_block lin3e566_weight lin3e584_row lin3e584_plan lin3e588_cost lin3e93_sweep lin3e572_step lin3e616_small lin3e570_ready lin3e521_scale lin3e619_guard lin3e619_short lin3e570_row lin3e229_hit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice childClock profile amount hitY hitValue.
From L3 Require Import lin3e622_first lin3e622_origin lin3e622_link lin3e614_cap lin3e614_gate lin3e619_select lin3e570_slots lin3e605_dispatch lin3e572_step lin3e566_weight.
Local Open Scope nat_scope.
Local Transparent childClock amount.
Definition firstSend k v :=
 sentAt (profile k 0) (amount k 0) 5 (N.of_nat v).
Definition newClock k := rowIn (profile k 1) (amount k 1).
Definition newPrice k := rowPrice (profile k 1) (amount k 1) 2.
Lemma clock_equal k : newClock k=childClock (profile k 0) (amount k 0).
Proof.
 destruct (profile_next k 0) as (_ & L & C).
 unfold newClock,rowIn,childClock,childTerm. rewrite L,C. cbn [amount]. unfold nextBase. reflexivity.
Qed.
Lemma three_calls k : 7<=k -> forall i,i<=3 -> routePaid (profile k 0) (amount k 0) i.
Proof.
 intro K. destruct (first_three k K) as ((_ & _ & _ & _ & _ & _ & _ & _ & T & _) & _).
 cbv beta iota zeta delta [desc base limit rowAt] in T. exact T.
Qed.
Definition readyNext k v :=
 let u:=firstSend k v in let d:=profile k 1 in let g:=newClock k in
 armed d u (g 0) (g 1) (g 2) (newPrice k) /\
 shortInterval (dP d) (g 0) u /\
 (4*hitY (dP d) (g 0%nat) (g 1%nat) (newPrice k)<=p4 (2*S (dP d)+2))%Z /\
 spacing (dP d) (altitude k 1).
Theorem next_guards k bare q gd v :
 7<=k -> lin3e605_dispatch.inRange k bare q gd -> boundedPayment k q v ->
 readyNext k v.
Proof.
 intros K G B.
 pose proof (three_calls k K 0 ltac:(lia)) as T.
 pose proof (first_three k K) as (L & _ & _ & F).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 assert (D:RegA (dP (profile k 1))) by exact (regA_PL k 5 ltac:(lia)).
 pose proof (proj1 (profile_next k 0)) as M.
 destruct (wide_row_gate _ _ _ v _ R M D (young_ok k K) T (credit_level k bare q v (proj1 G) (proj1 B)))
   as (_ & Seed & _).
 pose proof (armed_child _ _ K Seed) as A.
 split;[exact A|]. split.
 - exact (select_short k bare q gd v (profile k 0) (amount k 0) 0 (profile k 1) _ G B eq_refl R T M D (proj1 (proj2 (proj2 A)))).
 - exact (conj (proj2 (child_hit _ K)) (child_spacing k L)).
Qed.
