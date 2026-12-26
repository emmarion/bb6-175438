From L3 Require lin3e83_law lin3h17_e546_gate lin3i31_line.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i31_line.
Local Open Scope Z_scope.
Lemma root_wide ka Q : (9<=ka<=17)%nat -> (Q<=848*4^(ka-6))%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 assert (T:64<=Z.of_nat (4^(ka-6))).
 { replace (ka-6)%nat with (3+(ka-9))%nat by lia. rewrite Nat.pow_add_r.
   pose proof (Nat.pow_nonzero 4 (ka-9) ltac:(lia)). change (4^3)%nat with 64%nat. lia. }
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Local Opaque lin3h22_values.amountAt.
