(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From Coq Require Znumtheory.
From L3 Require Import d31_to_e16_pi d40_to_r20_jumpc e17_to_f74_low e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e485_to_e497_words
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e485_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok lin3e36_res
 lin3e485_digits lin3e485_slack.
Local Open Scope N_scope.
Definition digits d m := prefix_word d m [pB;pD].
Lemma last_word d m : lastP (digits d m)=pD.
Proof.
 unfold digits,prefix_word.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction (lead d) as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word d m : removelast (digits d m)++[pC;pC]=prefix_word d m [pB;pC;pC].
Proof.
 unfold digits,prefix_word.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_len d m t : length (prefix_word d m t)=(d+5+(2*m+length t))%nat.
Proof. unfold prefix_word. rewrite length_app,lead_length,altT_len. reflexivity. Qed.
Lemma prefix_space ka d m t l s :
 (10<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 3<=s ->
 exists a b, okS (prefix_word d m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros K E L T B. destruct (okS_alt t l s T m) as (v & A & D).
 destruct (prefix_slack d _ _ _ A ltac:(lia)) as (a & b & U & W).
 exists a,b. split;[exact U|].
 fold (prefix_word d m t) in W. rewrite prefix_len in W.
 assert (R:exists x,(d+5+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+2)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept ka d m :
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digits d m))) mod mZ h)%Z=true.
Proof.
 intros K E h. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digits d m)=h)
   by (unfold digits,h;rewrite prefix_len;cbn [length];lia).
 assert (D:NF (digits d m)).
 { unfold digits,prefix_word. apply NF_app. split;[apply lead_nf|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digits d m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digits d m))<mZ h)%Z).
 { pose proof (Tv_ub (digits d m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space ka d m [pB;pD] 21 7 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (a & b & A & B).
 destruct (prefix_space ka d m [pB;pC;pC] 85 32 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digits d m) a b f g).
 - unfold h. lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka K3). clear - H K R h;lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word.
 - exact A.
 - rewrite out_word. exact F.
 - clear - B K M R X Y h;lia.
 - clear - G K M R X Y h;lia.
Qed.
End lin3e485_word.

Module lin3e485_value.
Import lin3k_phi lin3s7_blk lin3e9_inv lin3e35_wok lin3e92_wok lin3e485_digits lin3e485_word.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma radix e : Z.of_N (4^N.of_nat e)=4^Z.of_nat e.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma digit_formula ka d m : (d+2*m=ka)%nat ->
 15*Z.of_N (Tv (digits d m))+Z.of_N (extra d)*mZ (ka+7)=
 320*4^Z.of_nat ka-32+128673*4^Z.of_nat (2*m+3).
Proof.
 intro E. pose proof (lead_value d) as F.
 pose proof (altT_Tv [pB;pD] m) as A.
 change (15*Tv (altT [pB;pD] m)+32*4^N.of_nat 2=15*32+32*4^N.of_nat (2*m+2))%N in A.
 apply (f_equal Z.of_N) in A,F.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!radix in A,F.
 rewrite N2Z.inj_mul,radix in A. rewrite radix in F.
 change (15*Z.of_N (Tv (altT [pB;pD] m))+512=480+32*4^Z.of_nat (2*m+2)) in A.
 change (15*Z.of_N (Tv (lead d))+Z.of_N (extra d)*4^Z.of_nat (S (length (lead d)))=
  514660+20*4^Z.of_nat d) in F.
 unfold digits,prefix_word. rewrite lin3e92_wok.Tv_app,N2Z.inj_add,N2Z.inj_mul,
   radix,altT_len. change (length [pB;pD]) with 2%nat.
 assert (V:mZ (ka+7)=4^Z.of_nat (S (length (lead d)))*4^Z.of_nat (2*m+2)).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. rewrite lead_length. f_equal. lia. }
 assert (X:16*4^Z.of_nat ka=4^Z.of_nat d*4^Z.of_nat (2*m+2)).
 { change 16 with (4^2). rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 assert (Y:4^Z.of_nat (2*m+3)=4*4^Z.of_nat (2*m+2)).
 { rewrite <-Z.pow_succ_r by lia. f_equal. lia. }
 rewrite V,Y. pose proof (f_equal (fun a=>a*4^Z.of_nat (2*m+2)) F) as G.
 cbn beta in G. ring_simplify in G. ring_simplify. lia.
Qed.
End lin3e485_value.

Module lin3e485_res.
Import Znumtheory lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok lin3e83_law lin3e89_tokj lin3e92_crossz
 lin3e485_digits lin3e485_word lin3e485_value lin3e92_inv.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma amount_balance ka i :
 (10<=ka)%nat -> (8<=i<=2*ka)%nat ->
 let r:=remT ka i 2 in let y:=Yq ka i 2 in
 15*(AP (PK ka)+1-r)=
  30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*y+
  320*lin3e83_law.uK ka-32+y.
Proof.
 intros K I r y. assert (H:(3<=ka)%nat) by lia.
 pose proof (tok_div3 ka H i 2 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KRv_eq in D by exact H. fold r in D.
 destruct (Yq_form ka i 2 ltac:(lia) ltac:(lia)) as (z & Z0 & _).
 rewrite (tokJ_5 _ _ _ _ Z0) in D. unfold KRv in D. rewrite !p2_pow in D.
 rewrite AP_K by exact H. pose proof (pow4_L (PK ka)).
 pose proof (pK_l ka). pose proof (uK_l ka ltac:(lia)).
 assert (U:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 unfold y. rewrite Z0. ring_simplify in D. ring_simplify. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma low_amount ka m :
 let i:=(m+3)%nat in
 Yq ka i 2=128673*4^Z.of_nat (2*m+3)+44370*4^(Z.of_nat ka+Z.of_nat (2*m+3)).
Proof.
 intro i. unfold Yq,cqK,lin3e83_law.uK. rewrite p2_pow.
 change (Z.of_nat (2-2)) with 0. rewrite Z.pow_0_r.
 replace (4*Z.of_nat i-6-8*0) with (2*Z.of_nat (2*m+3)) by (unfold i;lia).
 rewrite Z.pow_mul_r,Z.pow_add_r by lia. change (2^2) with 4. ring.
Qed.
Theorem digit_match ka d m : (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let i:=(m+3)%nat in
 remT ka i 2 mod mZ h = (AP (PK ka)+1-Z.of_N (Tv (digits d m))) mod mZ h.
Proof.
 intros K M D h i. pose proof (pK_big ka ltac:(lia)) as B.
 pose proof (amount_balance ka i K ltac:(unfold i;lia)) as A. cbv zeta in A.
 pose proof (low_amount ka m) as U. cbv zeta in U. fold i in U.
 pose proof (digit_formula ka d m D) as V. fold h in V.
 assert (T:(mZ h | 4^Z.of_nat (S (PK ka)))).
 { unfold mZ,h. apply pow_div92. unfold PK,pK in *. lia. }
 assert (R:(mZ h | Bq ka)).
 { unfold Bq. rewrite !p2_pow. apply Z.divide_sub_r;[apply Z.divide_add_r|].
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. lia.
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. clear - B K T h;lia.
   - apply mZ_div2. unfold h. lia. }
 assert (P:(mZ h | 2^(pK ka+3))) by (apply mZ_div2;unfold h;lia).
 assert (Q:(mZ h | 4^(Z.of_nat ka+Z.of_nat (2*m+3)))).
 { unfold mZ,h. apply pow_div92. clear - B K M P R T h i;lia. }
 apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 set (x:=AP (PK ka)+1-Z.of_N (Tv (digits d m))).
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (remT ka i 2-(x-mZ h*(x/mZ h))) with (-(x-remT ka i 2)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3].
 apply (Gauss _ 5);[|apply mZ_rp5].
 replace (5*(3*(x-remT ka i 2))) with
   (30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*Yq ka i 2+
    44370*4^(Z.of_nat ka+Z.of_nat (2*m+3))+Z.of_N (extra d)*mZ h).
 2:{ unfold x. unfold lin3e83_law.uK in A. clear - A P Q R T U V h i;lia. }
 apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|]|].
 - apply Z.divide_mul_r. exact T.
 - apply Z.divide_mul_r. exact P.
 - apply Z.divide_mul_l. apply Z.divide_mul_r. exact R.
 - apply Z.divide_mul_r. exact Q.
 - apply Z.divide_factor_r.
Qed.
End lin3e485_res.

Module lin3e486_value.
Import lin3k_phi lin3s7_blk lin3e9_inv lin3e35_wok lin3e92_wok lin3e485_value lin3e486_third lin3e486_accept.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma digit_formula3 ka d m : (d+2*m=ka)%nat ->
 15*Z.of_N (Tv (digits3 d m))+Z.of_N (carry3 d)*mZ (ka+7)=
 320*4^Z.of_nat ka-32+131375133*4^Z.of_nat (2*m+3).
Proof.
 intro E. pose proof (lead_value3 d) as F.
 pose proof (altT_Tv [pB;pD] m) as A.
 change (15*Tv (altT [pB;pD] m)+32*4^N.of_nat 2=15*32+32*4^N.of_nat (2*m+2))%N in A.
 apply (f_equal Z.of_N) in A,F.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!radix in A,F.
 rewrite N2Z.inj_mul,radix in A. rewrite radix in F.
 change (15*Z.of_N (Tv (altT [pB;pD] m))+512=480+32*4^Z.of_nat (2*m+2)) in A.
 change (15*Z.of_N (Tv (lead3 d))+Z.of_N (carry3 d)*4^Z.of_nat (S (length (lead3 d)))=
  525500500+20*4^Z.of_nat d) in F.
 unfold digits3,prefix_word3. rewrite lin3e92_wok.Tv_app,N2Z.inj_add,N2Z.inj_mul,
   radix,altT_len. change (length [pB;pD]) with 2%nat.
 assert (V:mZ (ka+7)=4^Z.of_nat (S (length (lead3 d)))*4^Z.of_nat (2*m+2)).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. rewrite lead_length3. f_equal. lia. }
 assert (X:16*4^Z.of_nat ka=4^Z.of_nat d*4^Z.of_nat (2*m+2)).
 { change 16 with (4^2). rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 assert (Y:4^Z.of_nat (2*m+3)=4*4^Z.of_nat (2*m+2)).
 { rewrite <-Z.pow_succ_r by lia. f_equal. lia. }
 rewrite V,Y. pose proof (f_equal (fun a=>a*4^Z.of_nat (2*m+2)) F) as G.
 cbn beta in G. ring_simplify in G. ring_simplify. lia.
Qed.
End lin3e486_value.

Module lin3e486_res.
Import Znumtheory lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok lin3e83_law lin3e89_tokj lin3e92_crossz
 lin3e92_inv lin3e486_third lin3e486_accept lin3e486_value.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma amount_balance3 ka i :
 (10<=ka)%nat -> (8<=i<=2*ka)%nat ->
 let r:=remT ka i 3 in let y:=Yq ka i 3 in
 15*(AP (PK ka)+1-r)=
  30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*y+
  320*lin3e83_law.uK ka-32+y.
Proof.
 intros K I r y. assert (H:(3<=ka)%nat) by lia.
 pose proof (tok_div3 ka H i 3 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KRv_eq in D by exact H. fold r in D.
 destruct (Yq_form ka i 3 ltac:(lia) ltac:(lia)) as (z & Z0 & _).
 rewrite (tokJ_5 _ _ _ _ Z0) in D. unfold KRv in D. rewrite !p2_pow in D.
 rewrite AP_K by exact H. pose proof (pow4_L (PK ka)).
 pose proof (pK_l ka). pose proof (uK_l ka ltac:(lia)).
 assert (U:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 unfold y. rewrite Z0. ring_simplify in D. ring_simplify. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e9_inv.mZ.
Lemma low_amount3 ka m :
 let i:=(m+5)%nat in
 Yq ka i 3=131375133*4^Z.of_nat (2*m+3)+45301770*4^(Z.of_nat ka+Z.of_nat (2*m+3)).
Proof.
 intro i. unfold Yq,cqK,lin3e83_law.uK. rewrite p2_pow.
 change (Z.of_nat (3-2)) with 1. rewrite Z.pow_1_r.
 replace (4*Z.of_nat i-6-8*1) with (2*Z.of_nat (2*m+3)) by (unfold i;lia).
 rewrite Z.pow_mul_r,Z.pow_add_r by lia. change (2^2) with 4. ring.
Qed.
Theorem digit_match3 ka d m : (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let i:=(m+5)%nat in
 remT ka i 3 mod mZ h = (AP (PK ka)+1-Z.of_N (Tv (digits3 d m))) mod mZ h.
Proof.
 intros K M D h i. pose proof (pK_big ka ltac:(lia)) as B.
 pose proof (amount_balance3 ka i K ltac:(unfold i;lia)) as A. cbv zeta in A.
 pose proof (low_amount3 ka m) as U. cbv zeta in U. fold i in U.
 pose proof (digit_formula3 ka d m D) as V. fold h in V.
 assert (T:(mZ h | 4^Z.of_nat (S (PK ka)))).
 { unfold mZ,h. apply pow_div92. unfold PK,pK in *. lia. }
 assert (R:(mZ h | Bq ka)).
 { unfold Bq. rewrite !p2_pow. apply Z.divide_sub_r;[apply Z.divide_add_r|].
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. lia.
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. clear - B K T h;lia.
   - apply mZ_div2. unfold h. lia. }
 assert (P:(mZ h | 2^(pK ka+3))) by (apply mZ_div2;unfold h;lia).
 assert (Q:(mZ h | 4^(Z.of_nat ka+Z.of_nat (2*m+3)))).
 { unfold mZ,h. apply pow_div92. lia. }
 apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 set (x:=AP (PK ka)+1-Z.of_N (Tv (digits3 d m))).
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);(clear - H P Q R T h;lia))).
 replace (remT ka i 3-(x-mZ h*(x/mZ h))) with (-(x-remT ka i 3)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3].
 apply (Gauss _ 5);[|apply mZ_rp5].
 replace (5*(3*(x-remT ka i 3))) with
   (30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*Yq ka i 3+
    45301770*4^(Z.of_nat ka+Z.of_nat (2*m+3))+Z.of_N (carry3 d)*mZ h).
 2:{ unfold x. unfold lin3e83_law.uK in A. clear - A P Q R T U V h i;lia. }
 apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|]|].
 - apply Z.divide_mul_r. exact T.
 - apply Z.divide_mul_r. exact P.
 - apply Z.divide_mul_l. apply Z.divide_mul_r. exact R.
 - apply Z.divide_mul_r. exact Q.
 - apply Z.divide_factor_r.
Qed.
End lin3e486_res.
