(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc e19_chain_to_chain e272_to_e501_sheet
 e27_to_e28_merge e28_to_e272_landing e35_to_e36_word e38_to_e772_index s_collision_to_shed.
From L3 Require lin3e580_cd.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e424_landing.
Import lin3r_round lin3k_phi lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma ad_sweep v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[pA;pDp]) ++ [0])) =
 Some (2::2::3::3::3::stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app. cbn [dg pdig app]. rewrite <-app_assoc.
 rewrite enc_app,(psweep_01app _ _ _ (dg_le1 v H)). reflexivity.
Qed.
Lemma ad_walk v : NF v ->
 lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::3::3::stk (dg v)++[3]) [Tp] =
 enc (2::dg (v++[pB;pA])++[0;1]).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::3::3::stk (dg v)++[3]=stk (1::dg v++[1;1;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[1;1;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 rewrite dg_app,<-app_assoc. reflexivity.
Qed.
End lin3e424_landing.

Module lin3e424_suffix.
Import lin3k_phi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e19_can lin3e28_crit.
Definition adB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pA;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pA;pDp]) &&
 match skipn (j-2) w with [pB;pA] => true | _ => false end.
Lemma ad_low n j e : (j<=n)%nat -> adB n j e=true ->
 exists u, lowW e n=u++[pB;pA] /\ okW (u++[pA;pDp]).
Proof.
 intros H F. unfold adB in F. cbv zeta in F. apply andb_prop in F as [F V]. refine (lin3zg_tail.tail_low pB pA n j e _ H _ F);[discriminate|].
 destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t q]]]; try discriminate;reflexivity.
Qed.
End lin3e424_suffix.

Module lin3e424_gate.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert lin3e28_crit
 lin3e28_cert lin3e424_suffix lin3zg_tail lin3e424_landing.
Definition adGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && adB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
(* The certificate for every hit value Y with 15Y < 44*4^n. *)
Theorem ad_childE P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> adGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail [pB;pA] [pA;pDp]) adB); [|exact ad_low|].
 - intros n i e. unfold adB. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
 - apply (cert_tail pB pA [3;3;3]%nat 0); [repeat constructor|reflexivity|repeat constructor|exact ad_sweep|(intros v V; cbn [iterC app]; rewrite (ad_walk v V); reflexivity)].
Qed.
End lin3e424_gate.

Module lin3e580_suffix.
Import lin3k_phi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e19_can lin3e28_crit.
Definition cdB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pC;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pC;pDp]) &&
 match skipn (j-2) w with [pD;pA] => true | _ => false end.
Lemma cd_low n j e : (j<=n)%nat -> cdB n j e=true ->
 exists u, lowW e n=u++[pD;pA] /\ okW (u++[pC;pDp]).
Proof.
 intros H F. unfold cdB in F. cbv zeta in F. apply andb_prop in F as [F V]. refine (lin3zg_tail.tail_low pD pC n j e _ H _ F);[discriminate|].
 destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t q]]]; try discriminate;reflexivity.
Qed.
End lin3e580_suffix.

Module lin3e580_gate.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert lin3e28_crit
 lin3e28_cert lin3e580_suffix lin3zg_tail lin3e580_cd.
Definition cdGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && cdB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
(* The certificate for every hit value Y with 15Y < 44*4^n. *)
Theorem cd_childE P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> cdGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail [pD;pA] [pC;pDp]) cdB); [|exact cd_low|].
 - intros n i e. unfold cdB. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
 - apply (cert_tail pD pC [3;3;2]%nat 0); [repeat constructor|reflexivity|repeat constructor|exact cd_sweep|(intros v V; cbn [iterC app]; rewrite (cd_walk v V); reflexivity)].
Qed.
End lin3e580_gate.

Module lin3e580_sound.
Import lin3e36_deb lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert lin3e424_gate lin3e580_gate lin3e273_merge.
Local Open Scope Z_scope.
Definition allGate n a j k y :=
 (lin3e273_merge.gate n a j k y || (adGate n a j k y || cdGate n a j k y))%bool.
(* every window, for every hit value with 15Y < 44*4^n *)
Theorem all_sharp P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (15*Y<44*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T W. refine (lin3zg_tail.sound_of (fun n y => allGate n a j k (y mod 4^N.of_nat (S j))%N=true) _ P n rho g Y H L R G E B T W).
 clear. intros P rho g c y Y L R G D A V U W. unfold allGate,lin3e273_merge.gate in W. rewrite !orb_true_iff in W. destruct W as [[W|W]|[W|W]].
 - exact (lin3e28_cert.cert_numC_sharp P rho g c y Y a j k L R G D A V U W).
 - exact (lin3e272_gate.frozen_childE P rho g c y Y a j k L R G D A V U W).
 - exact (ad_childE P rho g c y Y a j k L R G D A V U W).
 - exact (cd_childE P rho g c y Y a j k L R G D A V U W).
Qed.
Theorem all_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T. apply (all_sharp P n rho g Y a j k H L R G E B). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n)). lia.
Qed.
End lin3e580_sound.

Module lin3e581_pair.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_back lin3e17_abs lin3e575_pair lin3e424_suffix lin3e580_suffix.
Lemma shifted_suffix z h r x x' : (2<=h)%nat -> z mod 64=r -> r+4<64 ->
 lowW r 2=[x;pA] -> lowW (r+4) 2=[x';pD] ->
 exists v, length v=(h-2)%nat /\
   lowW z h=v++[x;pA] /\ lowW (z+4) h=v++[x';pD].
Proof.
 intros H Z0 T U V. set (a:=(h-2)%nat).
 exists (lowW (z/16) a). split;[apply lowW_length|].
 replace h with (a+2)%nat by (unfold a;lia).
 rewrite !lowW_app. change (4^N.of_nat 2) with 16.
 rewrite (lowW_mod z 2),(lowW_mod (z+4) 2).
 change (4^N.of_nat 3) with 64. rewrite Z0.
 pose proof (N.div_mod z 64 ltac:(lia)).
 assert (R:(z+4) mod 64=r+4) by (symmetry;apply (N.mod_unique _ _ (z/64));lia).
 rewrite R,U,V. split;[reflexivity|].
 rewrite (lowW_div4 a ((z+4)/16)),(lowW_div4 a (z/16)).
 rewrite !N.Div0.div_div. change (16*4) with 64.
 replace ((z+4)/64) with (z/64) by (apply (N.div_unique _ _ _ (r+4));lia). reflexivity.
Qed.
Lemma replaced n h y r x x' : (2<=h)%nat -> (y+1) mod 64=r -> r+4<64 ->
 lowW r 2=[x;pA] -> lowW (r+4) 2=[x';pD] ->
 okW (lowW (y+5) h) -> y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 exists v,length v=(h-2)%nat /\ lowW (y+1) h=v++[x;pA] /\
  Tv (v++[x';pDp])+4*N.of_nat n+7<=4^N.of_nat (S h) /\ okb (v++[x';pDp])=true.
Proof.
 intros H R A X Y V B. destruct (shifted_suffix _ h _ _ _ H R A X Y) as (v & L & E & D).
 replace (y+1+4) with (y+5) in D by lia.
 pose proof (Tv_lowW (y+5) h) as T. rewrite D in T,V.
 rewrite (N.mod_small (y+5) (4^N.of_nat (S h))) in T by (clear - B H T;lia).
 pose proof (improved_ok (v++[x'])) as F.
 rewrite <-!app_assoc in F. specialize (F V).
 destruct (ok_complete _ F) as (l & s & G).
 pose proof (proj2 (improve (v++[x']))) as J. rewrite <-!app_assoc in J.
 cbn [app] in G,J. exists v. rewrite J,(okS_okb _ _ _ G). repeat split;try assumption;(clear - B H T;lia).
Qed.
Lemma both_tests n h y :
 (2<=h)%nat -> ((y+1) mod 64=44 \/ (y+1) mod 64=12) ->
 okW (lowW (y+5) h) -> y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 adB n h (y+1)=true \/ cdB n h (y+1)=true.
Proof.
 intros H [R|R] V B.
 - left. destruct (replaced n h y 44 pB pA H R eq_refl eq_refl eq_refl V B) as (v & L & E & T & G).
   unfold adB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
   cbn [firstn skipn app]. rewrite app_nil_r,G, (proj2 (N.leb_le _ _) T). reflexivity.
 - right. destruct (replaced n h y 12 pD pC H R eq_refl eq_refl eq_refl V B) as (v & L & E & T & G).
   unfold cdB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
   cbn [firstn skipn app]. rewrite app_nil_r,G, (proj2 (N.leb_le _ _) T). reflexivity.
Qed.
End lin3e581_pair.

Module lin3e581_prices.
Import Individual62 lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e510_cert lin3e531_head lin3e28_crit lin3e581_pair lin3e424_gate
 lin3e580_gate lin3e580_sound.
Theorem both_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 N.of_nat (2*k+h+2)<=N.of_nat n -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> ((y+1) mod 64=44 \/ (y+1) mod 64=12) ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+5) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 allGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a D G F G2. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (G0:lin3e424_suffix.adB n h (y+1)=true \/ lin3e580_suffix.cdB n h (y+1)=true).
 { apply both_tests;try assumption;[lia|(clear - E H J K L M R0 U a; lia)]. }
 assert (R:(y+1) mod 4=0).
 { pose proof (N.div_mod (y+1) 64 ltac:((clear; lia))). symmetry. destruct R0;[apply (N.mod_unique _ _ (16*((y+1)/64)+11))|apply (N.mod_unique _ _ (16*((y+1)/64)+3))];(first [clear - D E H H0 H1 J K L M U a; (first [clear - D E H1 L M; lia | clear - D E L M; lia | lia]) | clear; lia | lia]). }
 assert (Y:y mod 4=3).
 { pose proof (N.div_mod (y+1) 4 ltac:((clear; lia))). symmetry;apply (N.mod_unique _ _ ((y+1)/4-1));(first [clear - E H H0 J K L M R R0 U a; (clear - E L M R; lia) | clear; lia | lia]). }
 assert (B:a+2*y+2=M) by (unfold a,M in *;(clear - D E L R U Y; lia)).
 assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);(clear - B D E H J K L M R0 U Y a; (first [clear - B D E L M U Y a; lia | clear - B D E L M Y; lia | lia])). }
 pose proof (fresh_head y h (8*N.of_nat n) H R ltac:(clear - U E L;(clear - E L M U; lia)) D G2 ltac:(fold M a;clear - B L;(clear - B L M a; lia)) ltac:((clear - B D E J M; lia))) as W.
 pose proof (second_ok a h D ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+1) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by lia;lia).
 assert (Vy:Tv (lowW (y+1) h)<=y+1) by (clear - U Ty L;rewrite (N.mod_small (y+1) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+1<M) by (clear - L U;lia).
 unfold allGate. apply orb_true_iff. right. unfold adGate,cdGate,crB,crB4. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+1) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y. change (3=?3) with true. cbv iota. rewrite W,(okS_okb _ _ _ P),Q.
 apply orb_true_iff. destruct G0 as [G0|G0];[left|right];rewrite G0,!andb_true_iff,!Nat.leb_le,!N.leb_le. all: fold M;clear - Va Vy Tb K H J S0 B L U;repeat split;try reflexivity;(first [clear - B H J K L M S0 Tb U Va a; (first [clear - B J K L M O S0 Tb U Va a; lia | clear - B K L M O; lia | clear - B J L M O; lia | clear - B L M S0; lia | clear - B L M O U Va a; lia | clear - B L M O Tb U a; lia | lia]) | clear - K; lia | clear - J; lia | clear - S0; lia | clear - B H J K L M Tb U Va a; lia | clear - B H J K L M Tb U a; lia | lia]).
Qed.
End lin3e581_prices.
