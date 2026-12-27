(* 11 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e12_to_e40_clsx e16_to_e16_chk e17_to_f74_low e19_chain_to_chain e22_aend_to_aend e267_to_e581_range e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e28_to_e272_landing e30_to_e40_chk e35_to_e36_word e38_to_e772_index e40_to_e108_tow e482_to_e492_test
 e485_to_e497_words.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e272_gate.
Import Individual62 ES_v3 lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert
 lin3e28_crit List Arith Lia NArith ZArith Bool lin3e28_cert lin3e272_suffix lin3zg_tail lin3e272_landing ListNotations.
Local Open Scope N_scope.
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

Module lin3e273_merge.
Import Individual62 ES_v3 lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e17_val
 lin3e17_valb lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e15_ucls
 lin3e15_cross List Arith Lia NArith ZArith Bool lin3e40_cross lin3e272_gate lin3e36_deb ListNotations.
Definition gate n a j k y := winC n a j k y || frozenGate n a j k y.
Lemma gate_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 gate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T W. refine (lin3zg_tail.sound_of (fun n y => gate n a j k (y mod 4^N.of_nat (S j))%N=true) _ P n rho g Y H L R G E B ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n));lia) W).
 clear. intros P rho g c y Y L R G D A V U W. apply orb_true_iff in W. destruct W as [W|W].
 - exact (cert_numC_sharp P rho g c y Y a j k L R G D A V U W).
 - exact (frozen_childE P rho g c y Y a j k L R G D A V U W).
Qed.
End lin3e273_merge.

Module lin3e273_level.
Import List lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law
 lin3e28_merge lin3e30_carry lin3e27_inv lin3e34_tr lin3e15_ucls lin3e40_lvg lin3e273_merge.
Local Open Scope Z_scope.
Section LvGI.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let B0 := B0of P M.
Local Notation lvOf := (lin3e34_tr.lvOf P).
Local Notation InvL := (lin3e34_tr.InvL P h c lam kap lo M).
Local Notation First := (lin3e34_tr.First h c lam kap lo).
Local Notation capS := (lin3e34_tr.capS lam kap M).
Local Notation newL := (lin3e34_tr.newL P).
Theorem carry_level X r rs g gf z (kc0 jc kk : nat) Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  gate PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  InvL (removelast l, (Y1 - 2)%N, None, None) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros HI HF HC l rl psiEd Yz H0 H5 HW. apply (lvG_carry_by cl P h c lam kap lo M ent k0 D0 HKc X r rs g gf z Y1 z' HI HF HC).
  intros rho g0 Hr Hg E. exact (gate_sound Pc PE rho g0 Yz kc0 jc kk ltac:(unfold PE, Pc, q; clear; lia) ltac:(unfold Pc; clear; lia) Hr Hg E H0 H5 HW).
Qed.
End LvGI.
End lin3e273_level.

Module lin3e489_map.
Import lin3k_phi lin3s7_blk lin3e19_head lin3e28_cert lin3e489_words.
Local Open Scope N_scope.
Lemma runB n t : rpu 1 (repeat pB n++t)=repeat pB n++rpu 1 t.
Proof.
 induction n;[reflexivity|].
 change (pB::rpu 1 (repeat pB n++t)=pB::(repeat pB n++rpu 1 t)).
 now rewrite IHn.
Qed.
Lemma turn3 n :
 forall c, Tv (wrW n)+c+7<=4^N.of_nat (S (n+25)) -> w3B c (ymW n)=true.
Proof.
 intros c H.
 change (andb (okb (lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))
   (Tv (lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp]))+c+7 <=?
      4^N.of_nat (S (length (lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))))=true).
 rewrite runB,<-app_assoc.
 change (andb (okb (wrW n)) (Tv (wrW n)+c+7<=?4^N.of_nat (S (length (wrW n))))=true).
 rewrite wr_len,wr_ok. exact (proj2 (N.leb_le _ _) H).
Qed.
Definition modulus n := 4503599627370496*4^N.of_nat n.
Definition number n := Tv (ymW n)+1.
Lemma power_scale n : 1<=4^N.of_nat n.
Proof. induction n;[reflexivity|]. rewrite Nat2N.inj_succ,N.pow_succ_r'. lia. Qed.
Lemma modulus_power n : 4^N.of_nat (S (n+25))=modulus n.
Proof.
 replace (S (n+25)) with (26+n)%nat by lia.
 rewrite Nat2N.inj_add,N.pow_add_r. reflexivity.
Qed.
Lemma number_eq n : 15*number n=34574126285075+1759218604441600*4^N.of_nat n.
Proof. unfold number. pose proof (ym_val n). lia. Qed.
Lemma number_bound n : 1<=number n /\ 2*number n+2<modulus n.
Proof. unfold modulus. pose proof (number_eq n). pose proof (power_scale n). lia. Qed.
Lemma ending n : number n mod 256=189.
Proof.
 pose proof (number_eq n) as E.
 assert (T:15*number n=15*189+256*(135055180790+6871947673600*4^N.of_nat n)) by lia.
 pose proof (N.div_mod (number n) 256 ltac:(lia)).
 pose proof (N.mod_lt (number n) 256 ltac:(lia)). lia.
Qed.
End lin3e489_map.

Module lin3e489_test.
Import lin3s7_blk lin3e22_climb lin3e28_cert lin3e482_checkwin lin3e489_words lin3e489_map.
Local Open Scope N_scope.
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
Lemma margins x q a b l r : 1<=x -> 8*q+7<=281474976710656*x ->
 3*a+35184372088832=12807111440334848*x+21354721574796 ->
 3*b+140737488355328=10696049115004928*x+85418886299208 ->
 3*l+35184372088832=351843720888320*x+42099197345856 ->
 3*r+140737488355328=12807111440334848*x+126907837841280 ->
 let M:=4503599627370496*x in
 a+4*q+7<=M /\ b+8*q+7<=M /\ l+4*q+7<=M /\ r+4*q+7<=M.
Proof. cbv zeta. intros. repeat split;(clear - H0 H1 H2 H3 H4;lia). Qed.
Local Opaque Tv number ymW ylW eaW ebW wrW modulus.
Lemma test_late n q :
 (N.of_nat (2*(n+24)+(n+25)+2)<=q) ->
 8*q+7<=4^N.of_nat (n+24) ->
 wquick q (n+24) (n+25) 0 (number n)=true.
Proof.
 intros Q S0. pose proof (ending n) as E.
 assert (F:(number n mod 4 =? 3)=false).
 { apply N.eqb_neq. pose proof (N.div_mod (number n) 256 ltac:(clear;lia)).
   pose proof (N.div_mod (number n) 4 ltac:(lia)). lia. }
 destruct (residues n) as (A & B & L & Y).
 unfold wquick. cbv zeta. change (p4 (S (n+25))) with (4^N.of_nat (S (n+25))).
 rewrite modulus_power,A,B,F,E,L,Y.
 assert (D:forall w, NF w -> length w=(n+25)%nat -> lowW (Tv w) (n+25)=w)
   by (intros w H J;rewrite <-J;apply lowW_Tv;exact H).
 rewrite (D _ (ea_nf n) (ea_len n)),(D _ (eb_nf n) (eb_len n)),
    (D _ (yl_nf n) (yl_len n)),(D _ (ym_nf n) (ym_len n)).
 rewrite ea_ok,eb_ok,yl_ok.
 pose proof S0 as Small.
 replace (n+24)%nat with (24+n)%nat in S0 by (clear;lia).
 rewrite Nat2N.inj_add,N.pow_add_r in S0.
 change (8*q+7<=281474976710656*4^N.of_nat n) in S0.
 destruct (margins _ _ _ _ _ _ (power_scale n) S0 (ea_val n) (eb_val n) (yl_val n) (wr_val n))
   as (Ha & Hb & Hl & Hr).
 assert (G:w3B (4*q) (ymW n)=true).
 { apply turn3. rewrite modulus_power. exact Hr. }
 rewrite G. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 repeat split;try reflexivity;try assumption;try (clear;lia).
Qed.
End lin3e489_test.

Module lin3e497_map.
Import lin3k_phi lin3s7_blk lin3e19_head lin3e28_cert lin3e497_words.
Local Open Scope N_scope.
Lemma turn3 n :
 forall c, Tv (wrW n)+c+7<=4^N.of_nat (S (n+65)) -> w3B c (ymW n)=true.
Proof.
 intros c H.
 change (andb (okb (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))
   (Tv (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp]))+c+7 <=?
      4^N.of_nat (S (length (lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::lin3k_phi.pA::pD::(rpu 1 (repeat pB n++ymT)++[pDp])))))=true).
 rewrite lin3e489_map.runB,<-app_assoc.
 change (andb (okb (wrW n)) (Tv (wrW n)+c+7<=?4^N.of_nat (S (length (wrW n))))=true).
 rewrite wr_len,wr_ok. exact (proj2 (N.leb_le _ _) H).
Qed.
Definition modulus n := 5444517870735015415413993718908291383296*4^N.of_nat n.
Definition number n := Tv (ymW n)+1.
Lemma power_scale n : 1<=4^N.of_nat n.
Proof. induction n;[reflexivity|]. rewrite Nat2N.inj_succ,N.pow_succ_r'. lia. Qed.
Lemma modulus_power n : 4^N.of_nat (S (n+65))=modulus n.
Proof.
 replace (S (n+65)) with (66+n)%nat by lia.
 rewrite Nat2N.inj_add,N.pow_add_r. reflexivity.
Qed.
Lemma number_eq n : 15*number n=161366746787297727326078920084685075+8307674973655724205648794126752153600*4^N.of_nat n.
Proof. unfold number. pose proof (ym_val n). lia. Qed.
Lemma number_bound n : 1<=number n /\ 2*number n+2<modulus n.
Proof. unfold modulus. pose proof (number_eq n). pose proof (power_scale n). lia. Qed.
Lemma ending n : number n mod 256=189.
Proof.
 pose proof (number_eq n) as E.
 assert (T:15*number n=15*189+256*(630338854637881747367495781580790+32451855365842672678315602057625600*4^N.of_nat n)) by lia.
 pose proof (N.div_mod (number n) 256 ltac:(lia)).
 pose proof (N.mod_lt (number n) 256 ltac:(lia)). lia.
Qed.
End lin3e497_map.

Module lin3e497_test.
Import lin3s7_blk lin3e22_climb lin3e28_cert lin3e482_checkwin lin3e497_words lin3e497_map.
Local Open Scope N_scope.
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
 rewrite N.mod_small by (clear - V y; lia). rewrite N.mod_small by lia.
 split;[lia|]. split.
 - symmetry. apply (N.mod_unique _ _ 3);lia.
 - rewrite N.mod_small by lia. split;[(clear - H2 V y;lia)|]. unfold y,number. lia.
Qed.
Lemma margins x q a b l r : 1<=x -> 8*q+7<=1329227995784915872903807060280344576*x ->
 3*a+166153499473114484112975882535043072=16330230542215583956559721639074173288448*x+101606800758195393182544314501169036 ->
 3*b+664613997892457936451903530140172288=16320261332247197087512943086122070704128*x+406427203032781572730177258004676168 ->
 3*l+166153499473114484112975882535043072=1661534994731144841129758825350430720*x+198426848830574029578191666551980096 ->
 3*r+664613997892457936451903530140172288=16330230542215583956559721639074173288448*x+600067299177538845521471962106298240 ->
 let M:=5444517870735015415413993718908291383296*x in
 a+4*q+7<=M /\ b+8*q+7<=M /\ l+4*q+7<=M /\ r+4*q+7<=M.
Proof. cbv zeta. intros. repeat split;lia. Qed.
Local Opaque Tv number ymW ylW eaW ebW wrW modulus.
Lemma test_late n q :
 (N.of_nat (2*(n+60)+(n+65)+2)<=q) ->
 8*q+7<=4^N.of_nat (n+60) ->
 wquick q (n+60) (n+65) 0 (number n)=true.
Proof.
 intros Q S0. pose proof (ending n) as E.
 assert (F:(number n mod 4 =? 3)=false).
 { apply N.eqb_neq. pose proof (N.div_mod (number n) 256 ltac:(lia)).
   pose proof (N.div_mod (number n) 4 ltac:(clear;lia)). lia. }
 destruct (residues n) as (A & B & L & Y).
 unfold wquick. cbv zeta. change (p4 (S (n+65))) with (4^N.of_nat (S (n+65))).
 rewrite modulus_power,A,B,F,E,L,Y.
 assert (D:forall w, NF w -> length w=(n+65)%nat -> lowW (Tv w) (n+65)=w)
   by (intros w H J;rewrite <-J;apply lowW_Tv;exact H).
 rewrite (D _ (ea_nf n) (ea_len n)),(D _ (eb_nf n) (eb_len n)),
    (D _ (yl_nf n) (yl_len n)),(D _ (ym_nf n) (ym_len n)).
 rewrite ea_ok,eb_ok,yl_ok.
 pose proof S0 as Small.
 replace (n+60)%nat with (60+n)%nat in S0 by (clear;lia).
 rewrite Nat2N.inj_add,N.pow_add_r in S0.
 change (8*q+7<=1329227995784915872903807060280344576*4^N.of_nat n) in S0.
 destruct (margins _ _ _ _ _ _ (power_scale n) S0 (ea_val n) (eb_val n) (yl_val n) (wr_val n))
   as (Ha & Hb & Hl & Hr).
 assert (G:w3B (4*q) (ymW n)=true).
 { apply turn3. rewrite modulus_power. exact Hr. }
 rewrite G. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 repeat split;try reflexivity;try assumption;try (clear;lia).
Qed.
End lin3e497_test.

Module lin3e511_win.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e503_back lin3e12_unit2 lin3e12_inv2 lin3e35_wok lin3e38_win lin3e510_bottom.
Local Open Scope N_scope.
Lemma head_upper x h :
 (4<=h)%nat -> x<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 exists u, lowW x h=wNF (pD::u) /\ NF u /\ okW (wNF u) /\ Tv (wNF (pD::u))=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/64) (h-3)).
 assert (E:lowW x h=wNF u).
 { replace h with (h-3+3)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 3).
   change (4^N.of_nat 4) with 256. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=wNF (pD::u)).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (wNF u)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 256 ltac:(clear;lia)). symmetry. apply (N.mod_unique _ _ (64*(x/256)+32));(clear - H H0 R;lia). }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';(clear - B H M R;lia)].
Qed.
Theorem landing_upper P h c x :
 (4<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+4-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 Wok2 P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (head_upper x h ltac:(lia) X M O) as (u & E & F & A & T).
 assert (R:okW (wIn u)) by
   (apply (improve u [pB;pD;pD] [pB;pD;pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 assert (S0:okW (wOut u)) by
   (apply (improve u [pB;pD;pD] [pC;pB;pB;pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ R) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 pose proof (okS_len _ _ _ D) as L. pose proof (okS_len _ _ _ G) as I.
 assert (W:length (wNF (pD::u))=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF (wNF (pD::u))) by (rewrite <-E;apply NF_lowW).
 refine (Wok2_word P h c (pD::u) _ _ _ _ ltac:(clear - H;lia) (proj2 H) C _ J W (okS_D _ _ _ D) (okS_D _ _ _ G) _ _).
 all: try (rewrite C,Y;exact (eq_sym T)).
 all: unfold wIn,wOut,wNF in L,I,W;rewrite length_app in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+3)) as P1;pose proof (pow4_Lp (length u+4)) as P2;
   replace h with (S (length u+3)) in B by (clear - M W Y;lia);
   replace (length u+4)%nat with (S (length u+3)) in I by (clear;lia);rewrite LpN_S in I;(clear - B I L M P1 W;lia).
Qed.
End lin3e511_win.

Module lin3e510_cert.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e22_climb lin3e509_shift lin3e510_bottom lin3e482_checkwin.
Local Open Scope N_scope.
Lemma second_ok a h : a mod 4=0 -> a<4^N.of_nat (S h) ->
 okW (lowW a h) -> okb (lowW (4*a+8) h)=true.
Proof.
 intros D B W. pose proof (Tv_lowW a h) as V. rewrite D,N.add_0_r,N.mod_small in V by lia.
 set (u:=lowW a h) in *.
 assert (F:NF u) by apply NF_lowW.
 assert (A:okW (u++[pB])).
 { apply (improve u [] [pB] eq_refl eq_refl ltac:(vm_compute;split;congruence) F).
   rewrite app_nil_r. exact W. }
 assert (E:Tv (u++[pB])=4*a+8).
 { rewrite Tv_app,V. reflexivity. }
 rewrite <-E.
 assert (L:(h<=length (u++[pB]))%nat) by (rewrite length_app;unfold u;rewrite lowW_length;lia).
 assert (T:okW (lowW (Tv (u++[pB])) h)).
 { apply (retain_ok _ _ _ L). rewrite lowW_Tv by (apply NF_app;split;[exact F|repeat constructor]). exact A. }
 destruct (ok_complete _ T) as (l & s & X). exact (okS_okb _ _ _ X).
Qed.
Theorem by_prices n k h y :
 (1<=k<=h)%nat -> (3<=h)%nat ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> y mod 256=189 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW (y+3) h) -> okW (lowW a h) ->
 wquick n k h 0 y=true.
Proof.
 intros K H J S0 L U R M a G F. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite R in D.
 assert (Y:y mod 4=1) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));(clear - D E H J K L M R U;lia)).
 assert (B:a+2*y+2=M) by (unfold a,M in *;(clear - D E H R U Y;lia)).
 assert (A:a mod 4=0).
 { replace a with ((4^N.of_nat h-128*(y/256)-95)*4) by lia. apply N.Div0.mod_mul. }
 clear D. assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);(clear - A B E H M R U Y a;lia). }
 pose proof (swapped y h (4*n) ltac:(clear - H;lia) R ltac:(clear - U E;lia) F ltac:(fold M a;clear - B L;lia)) as W.
 pose proof (second_ok a h A ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ G) as (l & s & T). destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+3) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by (clear - B M a;lia);(clear - M Ta a;lia)).
 assert (Vy:Tv (lowW (y+3) h)<=y+3) by (clear - U Ty L;rewrite (N.mod_small (y+3) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+3<M) by (clear - L U;lia).
 unfold wquick. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+3) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y,R,W,(okS_okb _ _ _ T),(okS_okb _ _ _ P),Q.
 change (1=?3) with false. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. fold M. clear - Va Vy Tb K H J S0 B L U. repeat split;try reflexivity;lia.
Qed.
End lin3e510_cert.

Module lin3e501_family.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e485_slack lin3e19_head lin3e28_cert lin3e489_stretch.
Local Open Scope N_scope.
Definition ends := (list ps * list ps)%type.
Definition grow (a:ends) n := stretch (fst a) (snd a) n.
Definition baseV a := Tv (grow a 0).
Definition slopeV (a:ends) := (3*Tv (fst a)+8)*4^N.of_nat (length (snd a)).
Definition radix n := 4^N.of_nat n.
Definition sizeV (a:ends) := (length (fst a)+length (snd a))%nat.
Lemma grow_len a n : length (grow a n)=(n+sizeV a)%nat.
Proof. unfold grow,sizeV. rewrite stretch_len. lia. Qed.
Lemma grow_value a n :
 3*Tv (grow a n)=3*baseV a+slopeV a*(radix n-1).
Proof.
 unfold grow,baseV,slopeV,radix. unfold grow.
 pose proof (stretch_val (fst a) (snd a) n) as V.
 pose proof (stretch_val (fst a) (snd a) 0) as W.
 change (4^N.of_nat 0) with 1 in W.
 pose proof (lin3e19_can.p4_pos n).
 replace (4^N.of_nat n) with (1+(4^N.of_nat n-1)) in V by lia.
 rewrite N.mul_add_distr_l in V. lia.
Qed.
Definition normalV (a:ends) := forallb nfz (fst a++snd a)=true.
Definition slackV (a:ends) :=
 forallb nfz (fst a)=true /\
 match okS (snd a) with None=>False | Some (_,s)=>loss (fst a)<=s end.
Lemma all_nf xs : forallb nfz xs=true -> NF xs.
Proof. rewrite forallb_forall,<-Forall_forall. exact (fun X=>X). Qed.
Lemma grow_nf a n : normalV a -> NF (grow a n).
Proof.
 intro H. apply all_nf,NF_app in H. apply stretch_nf;tauto.
Qed.
Lemma grow_ok a n : slackV a -> okb (grow a n)=true.
Proof.
 intros [H R]. destruct (okS (snd a)) as [[l s]|] eqn:E;[|contradiction].
 exact (stretch_ok _ _ n _ _ (all_nf _ H) E R).
Qed.
Definition turned (a:ends) : ends :=
 (rpu (plo (List.hd pB (fst a))) (List.tl (fst a)), rpu 1 (snd a)++[pDp]).
Definition turnsV (a:ends) :=
 fst a<>[] /\ lastb (plo (List.hd pB (fst a))) (List.tl (fst a))=1%nat.
Lemma grow_turn a n c :
 turnsV a -> slackV (turned a) ->
 Tv (grow (turned a) n)+c+7<=radix (S (length (grow (turned a) n))) ->
 w3B c (grow a n)=true.
Proof.
 intros [H R] U V. pose proof (grow_ok _ n U) as E.
 unfold grow,turned,stretch in V,E |- *. destruct a as [[|x p] t];[contradiction|].
 cbn [fst snd List.hd List.tl] in R,E,V |- *. cbn [app w3B].
 rewrite rpu_app,R,lin3e489_map.runB,<-!app_assoc,E.
 exact (proj2 (N.leb_le _ _) V).
Qed.
End lin3e501_family.

Module lin3e501_sheet.
Import lin3s7_blk lin3e22_climb lin3e501_family.
Local Open Scope N_scope.
Definition reserveV k h a :=
 sizeV a=h /\ slackV a /\ 2*baseV a+radix k+7<=2*radix (S h) /\
 2*slopeV a+3*radix k<=6*radix (S h).
Definition readV k h a := normalV a /\ reserveV k h a.
Lemma radix_scale n h : radix (n+h)=radix h+radix h*(radix n-1).
Proof.
 unfold radix. rewrite Nat2N.inj_add,N.pow_add_r.
 pose proof (lin3e19_can.p4_pos n). nia.
Qed.
Lemma next_scale n h : radix (S (n+h))=radix (S h)+radix (S h)*(radix n-1).
Proof. replace (S (n+h)) with (n+S h)%nat by lia. apply radix_scale. Qed.
Lemma reserve_word k h a n :
 reserveV k h a ->
 length (grow a n)=(n+h)%nat /\ okb (grow a n)=true /\
 2*Tv (grow a n)+radix (n+k)+7<=2*radix (S (n+h)).
Proof.
 intros (L & U & H & W). split;[rewrite grow_len,L;reflexivity|].
 split;[exact (grow_ok _ _ U)|].
 rewrite radix_scale,next_scale. pose proof (grow_value a n).
 pose proof (N.mul_le_mono_r _ _ (radix n-1) W).
 rewrite N.mul_add_distr_r,<-!N.mul_assoc in H1. lia.
Qed.
Lemma read_word k h a n :
 readV k h a -> lowW (Tv (grow a n)) (n+h)=grow a n /\
 okb (grow a n)=true /\ 2*Tv (grow a n)+radix (n+k)+7<=2*radix (S (n+h)).
Proof.
 intros [F T]. destruct (reserve_word _ _ _ n T) as (L & R). split;[|exact R].
 rewrite <-L. exact (lowW_Tv _ (grow_nf _ _ F)).
Qed.
Definition linesV h y a b l :=
 let M:=radix (S h) in let v:=baseV y+1 in
 2*v+2<M /\ 2*slopeV y<=3*M /\
 v mod 256=189 /\ slopeV y mod 256=0 /\
 baseV a+2*v+2=M /\ slopeV a+2*slopeV y=3*M /\
 4*baseV a+8=baseV b+3*M /\ 4*slopeV a=slopeV b+9*M /\
 v+3=baseV l /\ slopeV y=slopeV l.
Definition valueV y n := Tv (grow y n)+1.
Lemma radix_three n : exists x, radix n-1=3*x.
Proof.
 induction n as [|n [x E]].
 - exists 0. reflexivity.
 - exists (4*x+1). unfold radix in *. rewrite Nat2N.inj_succ,N.pow_succ_r'.
   pose proof (lin3e19_can.p4_pos n). lia.
Qed.
Lemma last_byte y n : (baseV y+1) mod 256=189 -> slopeV y mod 256=0 ->
 valueV y n mod 256=189.
Proof.
 intros H E. apply N.mod_divide in E;[|lia]. destruct E as [z Z].
 pose proof (grow_value y n) as G. destruct (radix_three n) as [u U]. rewrite Z,U in G. unfold valueV.
 replace (Tv (grow y n)+1) with ((baseV y+1)+(z*u)*256) by nia.
 rewrite N.Div0.mod_add. exact H.
Qed.
Lemma lines_ok h y a b l n :
 linesV h y a b l ->
 let M:=radix (S (n+h)) in let v:=valueV y n in
 2*v+2<M /\ v mod 256=189 /\
 Tv (grow a n)+2*v+2=M /\
 4*Tv (grow a n)+8=Tv (grow b n)+3*M /\
 v+3=Tv (grow l n).
Proof.
 intros (L & T & Y & R & A & B & C & D & E & F) M v.
 pose proof (grow_value y n) as Y1. pose proof (grow_value a n) as A1.
 pose proof (grow_value b n) as B1. pose proof (grow_value l n) as L1.
 pose proof (N.mul_le_mono_r _ _ (radix n-1) T) as T1.
 apply (f_equal (fun x=>x*(radix n-1))) in B,D,F.
 cbv beta in B,D,F. rewrite N.mul_add_distr_r in B,D.
 rewrite <-!N.mul_assoc in T1,B,D.
 unfold M,v,valueV. rewrite next_scale.
 split;[clear - Y1 L T1;lia|]. split;[apply last_byte;assumption|].
 split;[clear - Y1 A1 A B;lia|]. split;[clear - A1 B1 C D;lia|clear - Y1 L1 E F;lia].
Qed.
End lin3e501_sheet.
