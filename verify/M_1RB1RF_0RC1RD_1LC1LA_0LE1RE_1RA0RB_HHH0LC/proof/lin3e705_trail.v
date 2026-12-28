From L3 Require Import e134_to_i06_rear e478_to_f03_fits e83_to_e105_model.
From Coq Require Import Arith List Lia ZArith.
From L3 Require lin3e108_l1s lin3e478_seed.
Import lin3e83_law lin3e108_l1s lin3e134_fast lin3e478_ratio lin3e478_seed lin3e478_moves.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gen_end c p t : forall x a w pre b o r n,
 trlN n (map fst (genR c p x t a w (pre++[(b,o,r)])))=b+1.
Proof.
 induction t as [|t IH];intros.
 - cbn [genR]. induction pre as [|[[d e] f] pre I] in n|-*.
   + reflexivity.
   + cbn [app map fst trlN]. apply I.
 - cbn [genR]. apply (IH _ _ _ (_::pre)).
Qed.
Theorem last_count k y a v n : 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 trlN n (plan k y v)=a+1.
Proof.
 intros A B. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in T. rewrite T.
 apply (gen_end _ _ _ _ _ _ []).
Qed.
