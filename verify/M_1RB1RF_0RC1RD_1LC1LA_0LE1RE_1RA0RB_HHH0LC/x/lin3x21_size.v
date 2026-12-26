From L3 Require lin3e565_seed lin3i36_line lin3i38_kept lin3w09_cut.
From Coq Require Import List Lia ZArith PeanoNat.
Import ListNotations.
Lemma cut_ten P g x l h m mA ws : lin3w09_cut.cutsL P g (x::l) h m mA ws -> (10<=m)%nat.
Proof. intro C. inversion C;subst. unfold lin3e565_seed.thirdDate in *. lia. Qed.
Lemma cut_tenK P g x l h m mA ws : lin3i38_kept.cutsK P g (x::l) h m mA ws -> (10<=m)%nat.
Proof. intro C. inversion C;subst. unfold lin3e565_seed.thirdDate in *. lia. Qed.
Lemma bot_pow l : forall N h, (length l<=N)%nat -> lin3i36_line.aligned l h -> (13*4^N-3=lin3i36_line.botDate l h)%nat -> (10<=h)%nat.
Proof.
 induction l as [|[[d r] x] l IH];intros N h L A E.
 - pose proof (Nat.pow_nonzero 4 N ltac:(lia)) as P. unfold lin3i36_line.botDate in E. lia.
 - destruct N as [|N];[cbn [length] in L;lia|]. cbn [length] in L. destruct A as [Ex A].
   pose proof (Nat.pow_nonzero 4 N ltac:(lia)) as P.
   rewrite Nat.pow_succ_r' in E. unfold lin3i36_line.botDate in E at 1. unfold lin3e565_seed.thirdDate in E.
   apply (IH N h ltac:(lia) A). rewrite <-Ex. lia.
Qed.
Lemma top_ten d r N lc hc t : lin3i36_line.aligned ((d,r,(13*4^N-3)%nat)::lc) hc -> (length lc+t=N)%nat -> (10<=hc)%nat.
Proof. intros [E A] L. exact (bot_pow lc N hc ltac:(lia) A E). Qed.
