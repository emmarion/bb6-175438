From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e20_zone lin3e227_upper lin3e566_stream lin3e566_core lin3e570_row lin3e570_slots lin3e771_mass lin3e771_scale lin3e572_step lin3e318_three.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma paid_next d r h f b :
 let u:=localDate (S h) in let x:=rowPrice d r (u+3) in
 rapid d -> rowReady d r h -> 4^Z.of_nat (dP d)<=8*x ->
 nextRow d f -> kapLv (dlam d) (dkap d) (dP d)<=lamNext (dlam d)*4^Z.of_nat (Pnx (dP d)) ->
 (8<=h)%nat -> sentAt d r u (rowGap d r h)=rowIn f b h ->
 tollL (dP f)<=rowPrice f b h.
Proof.
 intros u x (L & K & _) H Price (Q & A & B) Bound Age Eq.
 pose proof (sent_floor d r h L K H Price) as M.
 fold u in M. rewrite Eq in M.
 apply charged_visit;[rewrite Q;exact (proj2 (proj2 (proj1 (proj2 H))))|
 rewrite A;unfold lamNext,muL;nia|rewrite Q,A,B;exact Bound|exact Age|].
 rewrite Q,A,B. exact M.
Qed.
