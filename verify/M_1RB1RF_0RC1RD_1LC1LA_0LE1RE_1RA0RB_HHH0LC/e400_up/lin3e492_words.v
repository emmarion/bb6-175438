From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e489_stretch.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ymP := [pD;pD;pD;pC;pB].
Definition ymT := [lin3k_phi.pA;pD;lin3k_phi.pA;pD;pD;pD;pD;lin3k_phi.pA;pD;pD;pD;pC;pC;pB;pB;pB;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pD;pC;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;lin3k_phi.pA;lin3k_phi.pA].
Definition ymW := stretch ymP ymT.
Lemma ym_val n :
 3*Tv (ymW n)+2417851639229258349412352=24178516392292583494123520*4^N.of_nat n+2890254614731800090509364.
Proof. exact (stretch_val ymP ymT n). Qed.
Lemma ym_len n : length (ymW n)=(n+44)%nat.
Proof. unfold ymW. rewrite stretch_len. unfold ymP,ymT. cbn [length]. lia. Qed.
Lemma ym_nf n : NF (ymW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Definition ylP := [pD;pD;pD;pC;pB].
Definition ylT := [lin3k_phi.pA;pD;lin3k_phi.pA;pD;pD;pD;pD;lin3k_phi.pA;pD;pD;pD;pC;pC;pB;pB;pB;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pD;pC;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;lin3k_phi.pA;pD;pD].
Definition ylW := stretch ylP ylT.
Lemma yl_val n :
 3*Tv (ylW n)+2417851639229258349412352=24178516392292583494123520*4^N.of_nat n+2890254614731800090509376.
Proof. exact (stretch_val ylP ylT n). Qed.
Lemma yl_len n : length (ylW n)=(n+44)%nat.
Proof. unfold ylW. rewrite stretch_len. unfold ylP,ylT. cbn [length]. lia. Qed.
Lemma yl_nf n : NF (ylW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma yl_ok n : okb (ylW n)=true.
Proof. exact (stretch_ok ylP ylT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition eaP := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pD;pB].
Definition eaT := [pC;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pD;pB;pB;pB;pD;pD;pC;pD;pC;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pC].
Definition eaW := stretch eaP eaT.
Lemma ea_val n :
 3*Tv (eaW n)+2417851639229258349412352=3665463085071555657709125632*4^N.of_nat n+1473045688224174867218316.
Proof. exact (stretch_val eaP eaT n). Qed.
Lemma ea_len n : length (eaW n)=(n+44)%nat.
Proof. unfold eaW. rewrite stretch_len. unfold eaP,eaT. cbn [length]. lia. Qed.
Lemma ea_nf n : NF (eaW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma ea_ok n : okb (eaW n)=true.
Proof. exact (stretch_ok eaP eaT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition ebP := [lin3k_phi.pA;lin3k_phi.pA;pD;pB].
Definition ebT := [pC;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pD;pB;pB;pB;pD;pD;pC;pD;pC;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pC;pB].
Definition ebW := stretch ebP ebT.
Lemma eb_val n :
 3*Tv (ebW n)+9671406556917033397649408=3520391986717800156744384512*4^N.of_nat n+5892182752896699468873288.
Proof. exact (stretch_val ebP ebT n). Qed.
Lemma eb_len n : length (ebW n)=(n+44)%nat.
Proof. unfold ebW. rewrite stretch_len. unfold ebP,ebT. cbn [length]. lia. Qed.
Lemma eb_nf n : NF (ebW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma eb_ok n : okb (ebW n)=true.
Proof. exact (stretch_ok ebP ebT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition wrP := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pD].
Definition wrT := [pB;pC;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pB;pC;lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pD;pB;pB;pB;pD;pD;pC;pD;pC;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pB;pD;pDp].
Definition wrW := stretch wrP wrT.
Lemma wr_val n :
 3*Tv (wrW n)+9671406556917033397649408=3665463085071555657709125632*4^N.of_nat n+8726600605911949915455360.
Proof. exact (stretch_val wrP wrT n). Qed.
Lemma wr_len n : length (wrW n)=(n+44)%nat.
Proof. unfold wrW. rewrite stretch_len. unfold wrP,wrT. cbn [length]. lia. Qed.
Lemma wr_ok n : okb (wrW n)=true.
Proof. exact (stretch_ok wrP wrT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
