From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e489_stretch.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ymP := [pD;pD;pD;pD;pD;pD;pC;pB].
Definition ymT := [lin3k_phi.pA;pD;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD;pC;pD;pD;lin3k_phi.pA;lin3k_phi.pA;pB;pB;pB;pB;pB;pD;lin3k_phi.pA;pB;pD;pC;pC;pB;pD;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pB;pB;pB;pC;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;lin3k_phi.pA;lin3k_phi.pA].
Definition ymW := stretch ymP ymT.
Lemma ym_val n :
 3*Tv (ymW n)+166153499473114484112975882535043072=1661534994731144841129758825350430720*4^N.of_nat n+198426848830574029578191666551980084.
Proof. exact (stretch_val ymP ymT n). Qed.
Lemma ym_len n : length (ymW n)=(n+65)%nat.
Proof. unfold ymW. rewrite stretch_len. unfold ymP,ymT. cbn [length]. lia. Qed.
Lemma ym_nf n : NF (ymW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Definition ylP := [pD;pD;pD;pD;pD;pD;pC;pB].
Definition ylT := [lin3k_phi.pA;pD;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD;pC;pD;pD;lin3k_phi.pA;lin3k_phi.pA;pB;pB;pB;pB;pB;pD;lin3k_phi.pA;pB;pD;pC;pC;pB;pD;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pB;pB;pB;pC;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;lin3k_phi.pA;pD;pD].
Definition ylW := stretch ylP ylT.
Lemma yl_val n :
 3*Tv (ylW n)+166153499473114484112975882535043072=1661534994731144841129758825350430720*4^N.of_nat n+198426848830574029578191666551980096.
Proof. exact (stretch_val ylP ylT n). Qed.
Lemma yl_len n : length (ylW n)=(n+65)%nat.
Proof. unfold ylW. rewrite stretch_len. unfold ylP,ylT. cbn [length]. lia. Qed.
Lemma yl_nf n : NF (ylW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma yl_ok n : okb (ylW n)=true.
Proof. exact (stretch_ok ylP ylT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition eaP := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pD;pB].
Definition eaT := [pC;pB;pB;pD;pC;pC;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;pD;pB;pB;pB;pB;lin3k_phi.pA;pB;pD;lin3k_phi.pA;lin3k_phi.pA;pC;pD;lin3k_phi.pA;pB;pB;pD;pC;pD;pB;pB;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pC].
Definition eaW := stretch eaP eaT.
Lemma ea_val n :
 3*Tv (eaW n)+166153499473114484112975882535043072=16330230542215583956559721639074173288448*4^N.of_nat n+101606800758195393182544314501169036.
Proof. exact (stretch_val eaP eaT n). Qed.
Lemma ea_len n : length (eaW n)=(n+65)%nat.
Proof. unfold eaW. rewrite stretch_len. unfold eaP,eaT. cbn [length]. lia. Qed.
Lemma ea_nf n : NF (eaW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma ea_ok n : okb (eaW n)=true.
Proof. exact (stretch_ok eaP eaT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition ebP := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pD;pB].
Definition ebT := [pC;pB;pB;pD;pC;pC;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;pD;pB;pB;pB;pB;lin3k_phi.pA;pB;pD;lin3k_phi.pA;lin3k_phi.pA;pC;pD;lin3k_phi.pA;pB;pB;pD;pC;pD;pB;pB;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pC;pB].
Definition ebW := stretch ebP ebT.
Lemma eb_val n :
 3*Tv (ebW n)+664613997892457936451903530140172288=16320261332247197087512943086122070704128*4^N.of_nat n+406427203032781572730177258004676168.
Proof. exact (stretch_val ebP ebT n). Qed.
Lemma eb_len n : length (ebW n)=(n+65)%nat.
Proof. unfold ebW. rewrite stretch_len. unfold ebP,ebT. cbn [length]. lia. Qed.
Lemma eb_nf n : NF (ebW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma eb_ok n : okb (ebW n)=true.
Proof. exact (stretch_ok ebP ebT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition wrP := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pD].
Definition wrT := [pB;pC;pB;pB;pD;pC;pC;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;pD;pB;pB;pB;pB;lin3k_phi.pA;pB;pD;lin3k_phi.pA;lin3k_phi.pA;pC;pD;lin3k_phi.pA;pB;pB;pD;pC;pD;pB;pB;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pDp].
Definition wrW := stretch wrP wrT.
Lemma wr_val n :
 3*Tv (wrW n)+664613997892457936451903530140172288=16330230542215583956559721639074173288448*4^N.of_nat n+600067299177538845521471962106298240.
Proof. exact (stretch_val wrP wrT n). Qed.
Lemma wr_len n : length (wrW n)=(n+65)%nat.
Proof. unfold wrW. rewrite stretch_len. unfold wrP,wrT. cbn [length]. lia. Qed.
Lemma wr_ok n : okb (wrW n)=true.
Proof. exact (stretch_ok wrP wrT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
