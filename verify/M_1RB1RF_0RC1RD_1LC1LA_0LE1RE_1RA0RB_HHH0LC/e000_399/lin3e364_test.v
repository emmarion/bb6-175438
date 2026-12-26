From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e213_train lin3e115_entry lin3e362_room lin3e360_head lin3e364_window lin3e363_contact lin3e220_merge lin3e222_guard lin3e28_cert lin3e222_child lin3e222_values lin3e213_pair lin3e364_carry lin3e364_bits lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition allowed ka a k0 u k :=
 forall c g, birth_cost (P0K ka) c -> Z.of_nat g=creditA ka 4 a c ->
 let w:=rear10 ka a g in
 4100<=w -> (0<childTest ka (i8K ka a) 3 w)%Z ->
 winC (2*S (PK ka)+2) k0 u k
  (Z.to_N (childTest ka (i8K ka a) 3 w) mod 4^N.of_nat (S u))=true.
Lemma residue_convert y : (0<y)%Z -> (y mod 16777216=4369085)%Z ->
 (Z.to_N y mod 4^N.of_nat 12=4369085)%N.
Proof.
 intros H Y. apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by lia. exact Y.
Qed.
Theorem window_six : allowed 6 1 10 11 0.
Proof.
 intros c g B G w W A.
 pose proof (residue_convert _ A (child_bits g (credit_low c g B G) W)) as E.
 rewrite E. exact wider.
Qed.
Theorem child_transition ka a k0 u k c g rho n l r t :
 3<=ka -> allowed ka a k0 u k ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka 4 a c ->
 let i:=i8K ka a in let w:=rear10 ka a g in
 4100<=w -> paidM ka i 3 rho n ->
 hit12 ka i w rho n l (WOv (sizeM ka) *> [S0]^^t *> r) ->
 (12*p4 (sizeM ka)<=Z.of_nat t)%Z ->
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t))%Z /\
 exists s m, childNumbers ka i 3 w s m /\
 mergedM ka l (kept ka i) w (WOv (sizeM ka) *> [S0]^^t *> r) rho n -[tm]->+
 ascent ka l (kept ka i) s m t r.
Proof.
 intros H D B G i w W P ((_ & A & U) & _) T.
 destruct (gap_child ka (S (sizeM ka)) t H (le_n _) ltac:(rewrite fourS;lia)) as (L & _ & V).
 split;[exact V|].
 destruct (window_child ka i 3 w rho n k0 u k H W P A U (D c g B G W A)) as (ct & s & inc & C & Y).
 exists s,(inc+n)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W P C Y).
 - exact (climb_child ka rho n w t l (kept ka i) r ct s inc C L).
Qed.
