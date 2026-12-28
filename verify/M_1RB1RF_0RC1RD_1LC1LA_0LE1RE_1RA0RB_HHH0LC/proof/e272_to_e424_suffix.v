(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue c4_to_r14_win c5_to_m1_frame d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass
 e1b_to_e1b_sim8 e28_to_e28_merge e28_to_xs8_can e31_cert_to_cert e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3e36_deb.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e272_landing.
Import lin3r_round lin3t_round lin3k_phi lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma frozen_sweep v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[pB;pDp]) ++ [0])) =
 Some (2::2::3::4::3::stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app. cbn [dg pdig app]. rewrite <-app_assoc.
 rewrite enc_app,(psweep_01app _ _ _ (dg_le1 v H)). reflexivity.
Qed.
Lemma frozen_turn v : NF v ->
 roundT (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::4::3::stk (dg v)++[3]) [Tp]) tE =
 Some (enc (2::dg (v++[pC;pA])++[0;1]),tE,0).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::4::3::stk (dg v)++[3]=stk (1::dg v++[1;2;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[1;2;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 change (enc (2::dg v++[1;2;1;0;0;1])) with (Tp::T1::enc (dg v++[1;2;1;0;0;1])).
 unfold roundT. rewrite enc_app.
 change [3] with (stk [1]). rewrite sw01 by exact (dg_le1 v H).
 cbn [app enc dt repeat sweepE Nat.leb Nat.sub].
 rewrite walk_stk by (try discriminate;reflexivity).
 rewrite dg_app,<-app_assoc. cbn [inc_head tl0 dg pdig app].
 rewrite !enc_app. reflexivity.
Qed.
End lin3e272_landing.

Module lin3zg_tail.
(* The child word that ends in any two digits a pA and becomes b pDp.  lin3e272_gate (pC -> pB), lin3e424_gate (pB -> pA) and lin3e580_gate (pD -> pC) are the instances.
   cert_tail : the certificate for one such word;  tail_low : the test on the low digits is enough;  sound_of : from a certificate for numbers Y of N to the form with Z and a legal child. *)
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c5_res lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e15_psi
 lin3r14_win lin3e19_land lin3e19_head lin3e19_chain lin3e19_can lin3e19_cert lin3e12_unit2 lin3e36_deb.
Definition okTail (t t' : list ps) (w : list ps) := exists v, w=v++t /\ okW (v++t').
Theorem cert_tail (a b : ps) (l : list nat) (r : nat) : NF [b] -> Tv [b;pDp] = Tv [a;pA] + 4 -> Forall (le 2) l ->
  (forall v, NF v -> lin3s_frame.psweep [3%nat] (enc (dg (v++[b;pDp]) ++ [0])%nat) = Some (2::2::l++stk (dg v)++[3])%nat) ->
  (forall v, NF v -> iterC r (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ l++stk (dg v)++[3])%nat [Tp]) tE = Some (enc (2::dg (v++[a;pA])++[0;1])%nat,tE,0%nat)) ->
  forall P rho gbc c Yd (kr ur : nat) w h0 W0,
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 2 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF w -> okTail [a;pA] [b;pDp] w -> length w=S P ->
  (Z.of_N (Tv w)-(4*Z.of_nat (S P)+8) = psi (FE (S P) tE) rho - Z.of_N (gbc-1))%Z ->
  (iterC kr (enc (2::dg w++[0;1])%nat) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur)) ->
  (h0 = 0 \/ h0 = 1) -> okW W0 -> fzl W0 = true -> length W0 = S P -> 1 <= valW W0 ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ sf <= 2 * LpN (2 * P + 3)) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros Hb HT Hl2 Hsw Htn P rho gbc c Yd kr ur w h0 W0 HP Hr Hg Ed EY Hn (v & -> & Hok) Hl Eq Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
  assert (V:NF v) by exact (proj1 (proj1 (NF_app _ _) Hn)).
  assert (Len:length (v++[b;pDp])=S P) by (rewrite length_app in *;exact Hl).
  assert (HE : ESt (S P) (v++[b;pDp]) (valW (v++[b;pDp])))
    by (unfold ESt; repeat split; [exact Hok|exact (fzl_fz v [b] V Hb)|exact Len|lia]).
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Val).
  apply (cert_exA _ P rho gbc c Yd 1 (r+kr) ur (v++[b;pDp]) h0 W0 2 (l++stk (dg v)++[3])%nat); try assumption.
  - lia.
  - exact (fzl_fz v [b] V Hb).
  - rewrite Val, nfrz_app, (nfrz_NF v V), Tv_app, HT. rewrite Tv_app in Eq. change (N.of_nat 1) with 1.
    assert (E1:nfrz [b;pDp]=1) by exact (nfrz_fz [] [b] ltac:(constructor) Hb). rewrite E1. cbn [length] in Eq |- *. lia.
  - exact (Hsw v V).
  - constructor;[lia|]. apply Forall_app. split;[exact Hl2|]. apply Forall_app. split;[apply stk_ge2|repeat constructor].
  - exact (iterC_add r kr _ _ _ _ _ _ _ _ (Htn v V) Hhead).
  - unfold OSt. repeat split; try assumption. lia.
Qed.
Lemma tail_low (a b : ps) n j e : let w:=lowW e j in let v:=firstn (j-2) w in sD [b;pDp] <= sD [a;pA] -> (j<=n)%nat -> skipn (j-2) w=[a;pA] ->
 (Tv (v++[b;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[b;pDp]) = true -> okTail [a;pA] [b;pDp] (lowW e n).
Proof.
 intros w v D H S F. apply andb_prop in F as [C O]. apply N.leb_le in C.
 assert (L:lowW e j=v++[a;pA]) by (rewrite <- S;symmetry;apply firstn_skipn).
 destruct (lowW_hi (n-j) j e) as [u U]. replace (n-j+j)%nat with n in U by lia.
 pose proof (NF_lowW e n) as T. rewrite U in T.
 exists (u++v). rewrite <- !app_assoc. split;[rewrite <-L;exact U|].
 apply okW_crit2;[exact (proj1 (proj1 (NF_app _ _) T))|exact (okb_ok _ O)|].
 pose proof (sD_NF_bnd _ (NF_lowW e n)) as B.
 rewrite lowW_length,U,L,!sD_app in B. rewrite !sD_app,length_app.
 pose proof (lowW_length e j) as J. rewrite L,length_app in J.
 cbn [length] in J |- *. replace (length v+2)%nat with j by lia. lia.
Qed.
Local Open Scope Z_scope.
Theorem sound_of (G : nat -> N -> Prop) :
 (forall P rho gbc c Yd Y, (2 <= P)%nat -> (rho <= LpN (S P) - 1)%N -> (4 <= gbc)%N ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) ->
  (15 * Y < 44 * p4 (S P))%N -> G (S P) Y ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ (sf <= 2 * LpN (2 * P + 3))%N) ->
 forall P n rho g Y, n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y -> 0<=Y -> 15*Y<44*4^Z.of_nat n -> G n (Z.to_N Y) ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\ (sf<=2*LpN (2*P+3))%N.
Proof.
 intros C P n rho g Y -> L R G4 E B T W. destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 apply (C P rho g _ y (Z.to_N Y) L ltac:(lia) G4 D A); [rewrite Z2N.id by exact B;symmetry;exact E| |exact W].
 apply N2Z.inj_lt. rewrite !N2Z.inj_mul,Z2N.id by exact B. rewrite N2Z.inj_pow,nat_N_Z. exact T.
Qed.
End lin3zg_tail.

Module lin3e272_suffix.
Import lin3k_phi lin3s7_blk lin3e19_can.
Definition freezeB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pB;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pB;pDp]) &&
 match skipn (j-2) w with [pC;pA] => true | _ => false end.
Lemma frozen_low n j e : (j<=n)%nat -> freezeB n j e=true ->
 exists u, lowW e n=u++[pC;pA] /\ okW (u++[pB;pDp]).
Proof.
 intros H F. unfold freezeB in F. cbv zeta in F. apply andb_prop in F as [F V]. refine (lin3zg_tail.tail_low pC pB n j e _ H _ F);[discriminate|].
 destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t q]]]; try discriminate;reflexivity.
Qed.
End lin3e272_suffix.

Module lin3e272_gate.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e28_crit lin3e28_cert lin3e272_suffix lin3zg_tail
 lin3e272_landing.
Definition frozenGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && freezeB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
(* The certificate for every hit value Y with 15Y < 44*4^n. *)
Theorem frozen_childE P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> frozenGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail [pC;pA] [pB;pDp]) freezeB); [|exact frozen_low|].
 - intros n i e. unfold freezeB. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
 - apply (cert_tail pC pB [3;4;3]%nat 1); [repeat constructor|reflexivity|repeat constructor|exact frozen_sweep|(intros v V; cbn [iterC app]; rewrite (frozen_turn v V); reflexivity)].
Qed.
End lin3e272_gate.

Module lin3e424_suffix.
Import lin3k_phi lin3s7_blk lin3e19_can.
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
