(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From BusyCoq Require TM.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e26_to_e485_digits e35_to_e36_word e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e485_slack.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_wok lin3e485_digits.
Fixpoint loss (w:list ps) : N := match w with
| [] => 0 | lin3k_phi.pA::v => 1+loss v | _::v => loss v end.
Lemma lead_bound d : loss (lead d)<=3.
Proof.
 do 7 (destruct d as [|d];[vm_compute;congruence|]).
 change (loss (core d)<=3). induction d as [|d IH];[vm_compute;congruence|].
 exact IH.
Qed.
Lemma lead_good d : List.hd pC (lead d)<>lin3k_phi.pA.
Proof. do 7 (destruct d as [|d];[discriminate|]). discriminate. Qed.
Lemma keep_slack w : NF w -> forall t l s, okS t=Some(l,s) -> loss w<=s ->
 exists l' s', okS (w++t)=Some(l',s') /\ s<=s'+loss w.
Proof.
 induction w as [|x w IH]; intros H t l s E B.
 - exists l,s. split;[exact E|lia].
 - inversion H as [|? ? F G];subst.
   assert (D:loss w<=s).
   { destruct x;cbn [loss] in B;lia. }
   destruct (IH G _ _ _ E D) as (v & r & L & U).
   assert (P:1<=v) by (rewrite (okS_len _ _ _ L);apply LpN_pos).
   cbn [app]. destruct x;try discriminate;
    change (okS (w++t)=Some(v,r)) in L;cbn [loss] in *;
    cbn [okS];rewrite L.
   all: try (eexists _,_;split;[reflexivity|lia]).
   rewrite (proj2 (N.leb_le 1 r) ltac:(lia)). eexists _,_;split;[reflexivity|lia].
Qed.
Lemma prefix_slack d t l s : okS t=Some(l,s) -> 3<=s ->
 exists l' s', okS (lead d++t)=Some(l',s') /\ LpN (length (lead d++t)-1)<=s'+1.
Proof.
 intros T B. pose proof (lead_nf d) as F. pose proof (lead_bound d) as V.
 pose proof (lead_good d) as G. pose proof (lead_length d) as L.
 destruct (lead d) as [|x w];[cbn in L;lia|].
 inversion F as [|? ? H U];subst.
 assert (M:loss w<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (v & a & R & _).
 pose proof (okS_len _ _ _ R) as Y.
 cbn [app length]. replace (S (length (w++t))-1)%nat with (length (w++t)) by lia.
 destruct x;try discriminate;try (exfalso;apply G;reflexivity).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
End lin3e485_slack.

Module lin3e486_third.
Import lin3k_phi lin3s7_blk.
Definition core3 (n:nat) := repeat pC n ++ [lin3k_phi.pA;pC;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA].
Definition lead3 (d:nat) :=
 match d with
 | 0%nat => [pD;pC;pD;pC;pB]
 | 1%nat => [pC;pD;pC;pD;pC;lin3k_phi.pA]
 | 2%nat => [pB;pC;pD;pC;pD;pB;lin3k_phi.pA]
 | 3%nat => [pB;pB;pC;pD;pC;pC;pB;lin3k_phi.pA]
 | 4%nat => [pC;pB;pB;pC;pD;pB;pC;pB;lin3k_phi.pA]
 | 5%nat => [pC;pC;pB;pB;pC;pC;pB;pC;pB;lin3k_phi.pA]
 | 6%nat => [pD;pC;pC;pB;pB;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 7%nat => [pB;pD;pC;pC;pB;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 8%nat => [pD;pB;pD;pC;pC;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 9%nat => [pD;pD;pB;pD;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 10%nat => [pD;pD;pD;pB;pD;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 11%nat => [pD;pD;pD;pD;pB;pC;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | S (S (S (S (S (S (S (S (S (S (S (S n))))))))))) => repeat pD 5 ++ core3 n
 end.
Definition carry3 (d:nat) : N := match d with
 | 0%nat => 128295
 | 1%nat => 32070
 | 2%nat => 8010
 | 3%nat => 1995
 | 4%nat => 495
 | 5%nat => 120
 | 6%nat => 30
 | _ => 0 end.
Lemma core_length3 n : length (core3 n)=(n+12)%nat.
Proof. unfold core3. rewrite length_app,repeat_length. reflexivity. Qed.
Lemma lead_length3 d : length (lead3 d)=(d+5)%nat.
Proof.
 do 12 (destruct d as [|d];[cbn;lia|]). cbn [lead3].
 rewrite length_app,repeat_length,core_length3. lia.
Qed.
Lemma core_value3 n : 15*Tv (core3 n)=525500500+20*4^N.of_nat (12+n).
Proof.
 induction n as [|n IH];[reflexivity|].
 change (15*(1*4^N.of_nat (S (length (core3 n)))+Tv (core3 n))=525500500+20*4^N.of_nat (12+S n)).
 rewrite core_length3. replace (S (n+12)) with (12+S n)%nat by lia.
 replace (12+S n)%nat with (S (12+n)) by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Lemma lead_value3 d :
 15*Tv (lead3 d)+carry3 d*4^N.of_nat (S (length (lead3 d)))=525500500+20*4^N.of_nat d.
Proof.
 do 12 (destruct d as [|d];[reflexivity|]).
 cbn [lead3 repeat app carry3 N.mul_0_l].
 change (15*Tv (core3 d)+0=525500500+20*4^N.of_nat (12+d)).
 rewrite core_value3. lia.
Qed.
Lemma lead_nf3 d : NF (lead3 d).
Proof.
 do 12 (destruct d as [|d];[repeat constructor|]).
 cbn [lead3 repeat app]. do 5 (constructor;[reflexivity|]).
 induction d as [|d IH];[repeat constructor|].
 change (NF (pC::core3 d)). constructor;[reflexivity|exact IH].
Qed.
End lin3e486_third.

Module lin3e486_accept.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok lin3e36_res
 lin3e485_slack lin3e486_third.
Lemma lead_bound3 d : loss (lead3 d)<=4.
Proof.
 do 12 (destruct d as [|d];[vm_compute;congruence|]).
 change (loss (core3 d)<=4). induction d as [|d IH];[vm_compute;congruence|].
 exact IH.
Qed.
Lemma lead_good3 d : List.hd pC (lead3 d)<>lin3k_phi.pA.
Proof. do 12 (destruct d as [|d];[discriminate|]). discriminate. Qed.
Lemma prefix_slack3 d t l s : okS t=Some(l,s) -> 4<=s ->
 exists l' s', okS (lead3 d++t)=Some(l',s') /\ LpN (length (lead3 d++t)-1)<=s'+1.
Proof.
 intros T B. pose proof (lead_nf3 d) as F. pose proof (lead_bound3 d) as V.
 pose proof (lead_good3 d) as G. pose proof (lead_length3 d) as L.
 destruct (lead3 d) as [|x w];[cbn in L;lia|].
 inversion F as [|? ? H U];subst.
 assert (M:loss w<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (v & a & R & _).
 pose proof (okS_len _ _ _ R) as Y.
 cbn [app length]. replace (S (length (w++t))-1)%nat with (length (w++t)) by lia.
 destruct x;try discriminate;try (exfalso;apply G;reflexivity).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
Definition prefix_word3 d m t := lead3 d ++ altT t m.
Definition digits3 d m := prefix_word3 d m [pB;pD].
Lemma last_word3 d m : lastP (digits3 d m)=pD.
Proof.
 unfold digits3,prefix_word3.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction (lead3 d) as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word3 d m : removelast (digits3 d m)++[pC;pC]=prefix_word3 d m [pB;pC;pC].
Proof.
 unfold digits3,prefix_word3.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_len3 d m t : length (prefix_word3 d m t)=(d+5+(2*m+length t))%nat.
Proof. unfold prefix_word3. rewrite length_app,lead_length3,altT_len. reflexivity. Qed.
Lemma prefix_space3 ka d m t l s :
 (10<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 4<=s ->
 exists a b, okS (prefix_word3 d m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros K E L T B. destruct (okS_alt t l s T m) as (v & A & D).
 destruct (prefix_slack3 d _ _ _ A ltac:(lia)) as (a & b & U & W).
 exists a,b. split;[exact U|].
 fold (prefix_word3 d m t) in W. rewrite prefix_len3 in W.
 assert (R:exists x,(d+5+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+2)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept3 ka d m :
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digits3 d m))) mod mZ h)%Z=true.
Proof.
 intros K E h. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digits3 d m)=h)
   by (unfold digits3,h;rewrite prefix_len3;cbn [length];lia).
 assert (D:NF (digits3 d m)).
 { unfold digits3,prefix_word3. apply NF_app. split;[apply lead_nf3|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digits3 d m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digits3 d m))<mZ h)%Z).
 { pose proof (Tv_ub (digits3 d m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space3 ka d m [pB;pD] 21 7 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (a & b & A & B).
 destruct (prefix_space3 ka d m [pB;pC;pC] 85 32 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digits3 d m) a b f g).
 - unfold h. lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka K3). clear - H K R h;lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word3.
 - exact A.
 - rewrite out_word3. exact F.
 - lia.
 - clear - G K M R X Y h;lia.
Qed.
End lin3e486_accept.

Module lin3e489_stretch.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e92_wok lin3e485_slack lin3e35_mwin lin3e35_wok.
Definition stretch p t n := p ++ repeat pB n ++ t.
Lemma stretch_len p t n : length (stretch p t n)=(length p+(n+length t))%nat.
Proof. unfold stretch. rewrite !length_app,repeat_length. reflexivity. Qed.
Lemma copies n t :
 3*Tv (repeat pB n++t)+8*4^N.of_nat (length t)=
 8*4^N.of_nat (length t)*4^N.of_nat n+3*Tv t.
Proof.
 induction n as [|n IH].
 - change (3*Tv t+8*4^N.of_nat (length t)=8*4^N.of_nat (length t)*1+3*Tv t). ring.
 - cbn [repeat app Tv tdg]. rewrite length_app,repeat_length.
   rewrite !Nat2N.inj_succ,!N.pow_succ_r',Nat2N.inj_add,N.pow_add_r.
   ring_simplify. ring_simplify in IH. nia.
Qed.
Lemma stretch_val p t n :
 3*Tv (stretch p t n)+8*4^N.of_nat (length t)=
 ((3*Tv p+8)*4^N.of_nat (length t))*4^N.of_nat n+3*Tv t.
Proof.
 pose proof (copies n t) as H.
 unfold stretch. rewrite (lin3e92_wok.Tv_app p),length_app,repeat_length,Nat2N.inj_add,N.pow_add_r.
 ring_simplify. ring_simplify in H. nia.
Qed.
Lemma stretch_nf p t n : NF p -> NF t -> NF (stretch p t n).
Proof.
 intros P T. apply NF_app. split;[exact P|].
 induction n;[exact T|]. constructor;[reflexivity|assumption].
Qed.
Lemma stretch_ok p t n l s : NF p -> okS t=Some (l,s) -> loss p<=s ->
 okb (stretch p t n)=true.
Proof.
 intros P T L.
 assert (F:exists a b, okS (repeat pB n++t)=Some(a,b) /\ s<=b).
 { induction n as [|n [a [b [E B]]]].
   - exists l,s. split;[exact T|lia].
   - change (exists a' b',okS (pB::(repeat pB n++t))=Some(a',b') /\ s<=b').
     assert (1<=a) by (rewrite (okS_len _ _ _ E);apply LpN_pos).
     cbn [okS]. rewrite E. eexists _,_. split;[reflexivity|lia]. }
 destruct F as (a & b & E & B).
 destruct (keep_slack _ P _ _ _ E ltac:(lia)) as (v & u & A & _).
 exact (okS_okb _ _ _ A).
Qed.
End lin3e489_stretch.

Module lin3e489_words.
Import lin3k_phi lin3s7_blk lin3e489_stretch.
Definition ymP := [pD;pD;pC;pB].
Definition ymT := [lin3k_phi.pA;pD;lin3k_phi.pA;pD;pD;lin3k_phi.pA;pC;pC;pD;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pB;pB;pB;pB;pB;lin3k_phi.pA;lin3k_phi.pA].
Definition ymW := stretch ymP ymT.
Lemma ym_val n :
 3*Tv (ymW n)+35184372088832=351843720888320*4^N.of_nat n+42099197345844.
Proof. exact (stretch_val ymP ymT n). Qed.
Lemma ym_len n : length (ymW n)=(n+25)%nat.
Proof. unfold ymW. rewrite stretch_len. unfold ymP,ymT. cbn [length]. lia. Qed.
Lemma ym_nf n : NF (ymW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Definition ylP := [pD;pD;pC;pB].
Definition ylT := [lin3k_phi.pA;pD;lin3k_phi.pA;pD;pD;lin3k_phi.pA;pC;pC;pD;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pB;pB;pB;pB;lin3k_phi.pA;pD;pD].
Definition ylW := stretch ylP ylT.
Lemma yl_val n :
 3*Tv (ylW n)+35184372088832=351843720888320*4^N.of_nat n+42099197345856.
Proof. exact (stretch_val ylP ylT n). Qed.
Lemma yl_len n : length (ylW n)=(n+25)%nat.
Proof. unfold ylW. rewrite stretch_len. unfold ylP,ylT. cbn [length]. lia. Qed.
Lemma yl_nf n : NF (ylW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma yl_ok n : okb (ylW n)=true.
Proof. exact (stretch_ok ylP ylT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition eaP := [lin3k_phi.pA;lin3k_phi.pA;pD;pB].
Definition eaT := [pC;pB;pC;lin3k_phi.pA;pB;pC;pC;pC;pB;pD;pD;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pD;pC].
Definition eaW := stretch eaP eaT.
Lemma ea_val n :
 3*Tv (eaW n)+35184372088832=12807111440334848*4^N.of_nat n+21354721574796.
Proof. exact (stretch_val eaP eaT n). Qed.
Lemma ea_len n : length (eaW n)=(n+25)%nat.
Proof. unfold eaW. rewrite stretch_len. unfold eaP,eaT. cbn [length]. lia. Qed.
Lemma ea_nf n : NF (eaW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma ea_ok n : okb (eaW n)=true.
Proof. exact (stretch_ok eaP eaT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition ebP := [lin3k_phi.pA;pD;pB].
Definition ebT := [pC;pB;pC;lin3k_phi.pA;pB;pC;pC;pC;pB;pD;pD;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pD;pC;pB].
Definition ebW := stretch ebP ebT.
Lemma eb_val n :
 3*Tv (ebW n)+140737488355328=10696049115004928*4^N.of_nat n+85418886299208.
Proof. exact (stretch_val ebP ebT n). Qed.
Lemma eb_len n : length (ebW n)=(n+25)%nat.
Proof. unfold ebW. rewrite stretch_len. unfold ebP,ebT. cbn [length]. lia. Qed.
Lemma eb_nf n : NF (ebW n).
Proof. apply stretch_nf;repeat constructor. Qed.
Lemma eb_ok n : okb (ebW n)=true.
Proof. exact (stretch_ok ebP ebT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
Definition wrP := [lin3k_phi.pA;lin3k_phi.pA;pD].
Definition wrT := [pB;pC;pB;pC;lin3k_phi.pA;pB;pC;pC;pC;pB;pD;pD;lin3k_phi.pA;pD;pB;pB;pB;pB;pB;pB;pD;pDp].
Definition wrW := stretch wrP wrT.
Lemma wr_val n :
 3*Tv (wrW n)+140737488355328=12807111440334848*4^N.of_nat n+126907837841280.
Proof. exact (stretch_val wrP wrT n). Qed.
Lemma wr_len n : length (wrW n)=(n+25)%nat.
Proof. unfold wrW. rewrite stretch_len. unfold wrP,wrT. cbn [length]. lia. Qed.
Lemma wr_ok n : okb (wrW n)=true.
Proof. exact (stretch_ok wrP wrT n _ _ ltac:(repeat constructor) eq_refl ltac:(vm_compute;congruence)). Qed.
End lin3e489_words.

Module lin3e497_words.
Import lin3k_phi lin3s7_blk lin3e489_stretch.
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
End lin3e497_words.
