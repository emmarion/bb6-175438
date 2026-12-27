(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e19_chain_to_chain e22_aend_to_aend e27_to_e28_merge e485_to_e497_words.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e482_checkwin.
Import Individual62 ES_v3 lin3s7_blk lin3e19_can List Arith Lia NArith ZArith Bool lin3e28_cert ListNotations.
Local Open Scope N_scope.
Definition wquick (n:N) (k0 j k : nat) (y : N) : bool :=
  let M := p4 (S j) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k0 && Nat.leb k0 j && (N.of_nat (2 * k0 + j + 2)<=?n) && (8 * n + 7 <=? p4 k0)
  && (okb (lowW ea j) && (Tv (lowW ea j) + 4*n+7 <=? 4^N.of_nat (S j))) && (okb (lowW eb j) && (Tv (lowW eb j) + 8*n+7 <=? 4^N.of_nat (S j)))
  && (if y mod 4 =? 3 then
        let yl := (y + 1) mod M in (okb (lowW yl j) && (Tv (lowW yl j) + 4*n+7 <=? 4^N.of_nat (S j))) && head1B k (lowW yl j) (8 * n)
      else
        let yl := (y + 3) mod M in
        (y mod 256 =? 189) && Nat.leb 3 j && (okb (lowW yl j) && (Tv (lowW yl j) + 4*n+7 <=? 4^N.of_nat (S j))) && w3B (4 * n) (lowW (y - 1) j)).
Lemma numeric_width n k j t y : winC n k j t y=wquick (N.of_nat n) k j t y.
Proof.
 unfold winC,wquick.
 replace (Nat.leb (2*k+j+2) n) with (N.of_nat (2*k+j+2)<=?N.of_nat n).
 - reflexivity.
 - destruct (Nat.leb _ _) eqn:A;symmetry.
   + apply Nat.leb_le in A. symmetry. apply N.leb_le. lia.
   + apply Nat.leb_gt in A. symmetry. apply N.leb_gt. lia.
Qed.
End lin3e482_checkwin.

Module lin3e492_words.
Import lin3k_phi lin3s7_blk lin3e489_stretch.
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
End lin3e492_words.

Module lin3e492_map.
Import lin3k_phi lin3s7_blk lin3e19_head lin3e28_cert lin3e492_words.
Lemma runB n t : rpu 1 (repeat pB n++t)=repeat pB n++rpu 1 t.
Proof.
 induction n;[reflexivity|].
 change (pB::rpu 1 (repeat pB n++t)=pB::(repeat pB n++rpu 1 t)).
 now rewrite IHn.
Qed.
Lemma turn3 n :
 forall c, Tv (wrW n)+c+7<=4^N.of_nat (S (n+44)) -> w3B c (ymW n)=true.
Proof.
 intros c H.
 change (andb (okb (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))
   (Tv (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp]))+c+7 <=?
      4^N.of_nat (S (length (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))))=true).
 rewrite runB,<-app_assoc.
 change (andb (okb (wrW n)) (Tv (wrW n)+c+7<=?4^N.of_nat (S (length (wrW n))))=true).
 rewrite wr_len,wr_ok. exact (proj2 (N.leb_le _ _) H).
Qed.
Definition modulus n := 1237940039285380274899124224*4^N.of_nat n.
Definition number n := Tv (ymW n)+1.
Lemma power_scale n : 1<=4^N.of_nat n.
Proof. induction n;[reflexivity|]. rewrite Nat2N.inj_succ,N.pow_succ_r'. lia. Qed.
Lemma modulus_power n : 4^N.of_nat (S (n+44))=modulus n.
Proof.
 replace (S (n+44)) with (45+n)%nat by lia.
 rewrite Nat2N.inj_add,N.pow_add_r. reflexivity.
Qed.
Lemma number_eq n : 15*number n=2362014877512708705485075+120892581961462917470617600*4^N.of_nat n.
Proof. unfold number. pose proof (ym_val n). lia. Qed.
Lemma number_bound n : 1<=number n /\ 2*number n+2<modulus n.
Proof. unfold modulus. pose proof (number_eq n). pose proof (power_scale n). lia. Qed.
Lemma ending n : number n mod 256=189.
Proof.
 pose proof (number_eq n) as E.
 assert (T:15*number n=15*189+256*(9226620615284018380790+472236648286964521369600*4^N.of_nat n)) by lia.
 pose proof (N.div_mod (number n) 256 ltac:(lia)).
 pose proof (N.mod_lt (number n) 256 ltac:(lia)). lia.
Qed.
End lin3e492_map.

Module lin3e492_test.
Import lin3s7_blk lin3e22_climb lin3e28_cert lin3e482_checkwin lin3e492_words lin3e492_map.
Lemma residues n :
 let y:=number n in let M:=modulus n in
 (M-(2*y+2) mod M) mod M=Tv (eaW n) /\
 (4*Tv (eaW n)+8) mod M=Tv (ebW n) /\
 (y+3) mod M=Tv (ylW n) /\ y-1=Tv (ymW n).
Proof.
 intros y M. pose proof (number_bound n) as [L U]. fold y M in L,U.
 pose proof (number_eq n) as V. fold y in V.
 pose proof (power_scale n). pose proof (ea_val n).
 pose proof (eb_val n). pose proof (yl_val n).
 unfold M,modulus in *.
 rewrite N.mod_small by lia. rewrite N.mod_small by lia.
 split;[lia|]. split.
 - symmetry. apply (N.mod_unique _ _ 3);lia.
 - rewrite N.mod_small by lia. split;[lia|]. unfold y,number. lia.
Qed.
Lemma margins x q a b l r : 1<=x -> 8*q+7<=19342813113834066795298816*x ->
 3*a+2417851639229258349412352=3665463085071555657709125632*x+1473045688224174867218316 ->
 3*b+9671406556917033397649408=3520391986717800156744384512*x+5892182752896699468873288 ->
 3*l+2417851639229258349412352=24178516392292583494123520*x+2890254614731800090509376 ->
 3*r+9671406556917033397649408=3665463085071555657709125632*x+8726600605911949915455360 ->
 let M:=1237940039285380274899124224*x in
 a+4*q+7<=M /\ b+8*q+7<=M /\ l+4*q+7<=M /\ r+4*q+7<=M.
Proof. cbv zeta. intros. repeat split;lia. Qed.
Local Opaque Tv number ymW ylW eaW ebW wrW modulus.
Lemma test_late n q :
 (N.of_nat (2*(n+42)+(n+44)+2)<=q) ->
 8*q+7<=4^N.of_nat (n+42) ->
 wquick q (n+42) (n+44) 0 (number n)=true.
Proof.
 intros Q S0. pose proof (ending n) as E.
 assert (F:(number n mod 4 =? 3)=false).
 { apply N.eqb_neq. pose proof (N.div_mod (number n) 256 ltac:(lia)).
   pose proof (N.div_mod (number n) 4 ltac:(lia)). clear - E H H0;lia. }
 destruct (residues n) as (A & B & L & Y).
 unfold wquick. cbv zeta. change (p4 (S (n+44))) with (4^N.of_nat (S (n+44))).
 rewrite modulus_power,A,B,F,E,L,Y.
 assert (D:forall w, NF w -> length w=(n+44)%nat -> lowW (Tv w) (n+44)=w)
   by (intros w H J;rewrite <-J;apply lowW_Tv;exact H).
 rewrite (D _ (ea_nf n) (ea_len n)),(D _ (eb_nf n) (eb_len n)),
    (D _ (yl_nf n) (yl_len n)),(D _ (ym_nf n) (ym_len n)).
 rewrite ea_ok,eb_ok,yl_ok.
 pose proof S0 as Small.
 replace (n+42)%nat with (42+n)%nat in S0 by (clear;lia).
 rewrite Nat2N.inj_add,N.pow_add_r in S0.
 change (8*q+7<=19342813113834066795298816*4^N.of_nat n) in S0.
 destruct (margins _ _ _ _ _ _ (power_scale n) S0 (ea_val n) (eb_val n) (yl_val n) (wr_val n))
   as (Ha & Hb & Hl & Hr).
 assert (G:w3B (4*q) (ymW n)=true).
 { apply turn3. rewrite modulus_power. exact Hr. }
 rewrite G. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 repeat split;try reflexivity;try assumption;try (clear;lia).
Qed.
End lin3e492_test.
