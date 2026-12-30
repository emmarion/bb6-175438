(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass
 e1b_to_e1b_sim8 e28_to_e28_merge e28_to_xs8_can e31_cert_to_cert e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3e9_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e272_landing.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
(* For these landings e/4 ends in the base-four pair DA, CA or BA,
   of value 3, 7 or 11. Adding one changes it to CD, BD or AD.
   The child uses the marked final D. Only CA needs another round. *)
Inductive carry := DA | CA | BA.
Definition src t := match t with DA => pD | CA => pC | BA => pB end.
Definition dst t := match t with DA => pC | CA => pB | BA => pA end.
Definition residue t := Tv [src t;pA].
Local Open Scope nat_scope.
Definition tokens t := match t with DA => [3;3;2] | CA => [3;4;3] | BA => [3;3;3] end.
Definition turns t := match t with CA => 1 | _ => 0 end.
Lemma carry_sweep t v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[dst t;pDp]) ++ [0])) =
 Some (2::2::tokens t++stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app,<-app_assoc,enc_app,(psweep_01app _ _ _ (dg_le1 v H)).
 destruct t; reflexivity.
Qed.
Lemma carry_walk t v : NF v ->
 iterC (turns t) (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ tokens t++stk (dg v)++[3]) [Tp]) tE =
 Some (enc (2::dg (v++[src t;pA])++[0;1]),tE,0).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 set (d:=match t with DA=>[0;1] | CA=>[1;2] | BA=>[1;1] end ++ [1;0;0;1]).
 assert (E:3::2::2::tokens t++stk (dg v)++[3]=stk (1::dg v++d)).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. destruct t; reflexivity. }
 rewrite E, wfold_stk.
 rewrite dg_app,<-app_assoc. destruct t; [reflexivity| |reflexivity].
 apply iterC_one.
 change (enc (2::dg v++d)) with (Tp::T1::enc (dg v++[1;2;1;0;0;1])).
 unfold roundT, rest. rewrite enc_app.
 change [3] with (stk [1]). rewrite sw01 by exact (dg_le1 v H).
 cbn [app enc dt repeat sweepE Nat.leb Nat.sub].
 rewrite walk_stk by (try discriminate;reflexivity).
 cbn [inc_head tl0 dg pdig app]. rewrite !enc_app. reflexivity.
Qed.
End lin3e272_landing.

Module lin3zg_tail.
Import lin3k_phi lin3s7_blk lin3r14_win lin3r20_jumpc lin3e9_inv lin3e17_abs lin3e19_can lin3e272_landing.
(* lowW reads e/4, so its two low digits ignore e mod 4 even when e
   is not aligned. The remaining digits read the quotient e/64. *)
Lemma read_two e i : lowW e (S (S i)) =
 lowW (4*(e/64)) i ++ lowW (4*((e mod 64)/4)) 2.
Proof.
 replace (S (S i)) with (i+2)%nat by lia. rewrite lowW_app.
 rewrite (lin3r20_jumpc.lowW_mod e 2),(lowW_div4 2),(lowW_div4 i),N.Div0.div_div.
 reflexivity.
Qed.
Definition carryB t (n j:nat) e :=
 match j with
 | S (S i) =>
   let z:=e mod p4 (S j) in let w:=lowW (4*(z/64)) i ++ [dst t;pDp] in
   (4*((z mod 64)/4)=?residue t) && okb w && (Tv w+4*N.of_nat n+7 <=? p4 (S j))
 | _ => false
 end.
Lemma carry_mod t n j e : carryB t n j (e mod p4 (S j)) = carryB t n j e.
Proof. destruct j as [|[|i]]; try reflexivity. unfold carryB. rewrite N.Div0.mod_mod. reflexivity. Qed.
Definition okTail t w := exists v, w=v++[src t;pA] /\ okW (v++[dst t;pDp]).
Lemma carry_low t n j e : (j<=n)%nat -> carryB t n j e=true ->
 okTail t (lowW e n).
Proof.
 destruct j as [|[|i]]; try discriminate.
 intros H F. unfold carryB in F. cbv zeta in F.
 rewrite !andb_true_iff,N.leb_le,N.eqb_eq in F. destruct F as [[R O] C].
 set (j:=S (S i)) in *. set (z:=e mod p4 (S j)) in *. set (v:=lowW (4*(z/64)) i) in *.
 assert (L:lowW e j=v++[src t;pA]).
 { rewrite lin3r20_jumpc.lowW_mod. fold z. unfold j. rewrite read_two,R. destruct t; reflexivity. }
 destruct (lowW_hi (n-j) j e) as [u U]. replace (n-j+j)%nat with n in U by lia.
 pose proof (NF_lowW e n) as T. pose proof (lowW_length e n) as B. rewrite U in T,B.
 exists (u++v). rewrite <- !app_assoc. split;[rewrite <-L;exact U|].
 refine (extend_window u _ n j (proj1 (proj1 (NF_app _ _) T)) _ _ (okb_ok _ O) C).
 - rewrite length_app,lowW_length in B. lia.
 - rewrite length_app. unfold v,j. rewrite lowW_length. cbn [length]. lia.
Qed.
End lin3zg_tail.

Module lin3e272_gate.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e15_psi
 lin3r14_win lin3e19_land lin3e19_head lin3e19_chain lin3e19_can lin3e28_cert lin3zg_tail lin3e272_landing.
Definition frozenGate := gateT (carryB CA).
Theorem carry_child t P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> gateT (carryB t) (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 apply (word_child (okTail t) (carryB t) (carry_mod t) (carry_low t)).
 clear - t.
 intros P rho gbc c Yd kr ur w h0 W0 HP Hr Hg Ed EY Hn (v & -> & Hok) Hl Eq Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
 assert (V:NF v) by exact (proj1 (proj1 (NF_app _ _) Hn)).
 assert (Len:length (v++[dst t;pDp])=S P) by (rewrite length_app in *;exact Hl).
 pose proof (okW_fzl _ Hok) as F.
 assert (HE:ESt (S P) (v++[dst t;pDp]) (valW (v++[dst t;pDp]))) by (repeat split;try assumption;lia).
 destruct (ESt_facts _ _ _ HE) as (_ & _ & Val).
 apply (cert_exA _ P rho gbc c Yd 1 (turns t+kr) ur (v++[dst t;pDp]) h0 W0 2 (tokens t++stk (dg v)++[3])%nat); try assumption.
 - lia.
 - assert (E:Tv [dst t;pDp]=Tv [src t;pA]+4) by (destruct t;reflexivity).
   assert (M:nfrz [dst t;pDp]=1) by (destruct t;reflexivity).
   rewrite Val,nfrz_app,(nfrz_NF v V),M,Tv_app,E. rewrite Tv_app in Eq.
   cbn [length] in Eq |- *. change (N.of_nat 1) with 1. lia.
 - exact (carry_sweep t v V).

 - exact (iterC_add (turns t) kr _ _ _ _ _ _ _ _ (carry_walk t v V) Hhead).
 - unfold OSt. repeat split; try assumption. lia.
Qed.
End lin3e272_gate.
