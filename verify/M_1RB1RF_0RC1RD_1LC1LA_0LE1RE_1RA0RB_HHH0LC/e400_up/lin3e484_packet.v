From L3 Require lin3r14_win lin3s7_cells.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e13_turn lin3b1_jump lin3r20_round lin3e82_word.
Import ListNotations.
From L3 Require Import lin3r20_jumpc lin3e21_reg lin3d14_kappa lin3s7_blk lin3e356_width lin3e136_gap lin3e19_head lin3e19_can lin3e19_land lin3e21_pass lin3e106_width lin3e357_left lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma packet_cells (h n:nat) w : NF w -> (h<=1)%nat ->
 lsLen (packetK (n,chW h w))=(6*length w+15+N.to_nat (cellsW w)+h+n)%nat.
Proof.
 intros F H. unfold packetK,chK,chD. cbn [snd fst].
 rewrite lsLen_app,stk_len. unfold chW. rewrite dg_rp by assumption.
 rewrite rl_enc. cbn [length dsum lsLen]. rewrite !length_app,!dsum_app.
 pose proof (rl_dg w) as D. rewrite rl_enc in D.
 cbn [length dsum]. rewrite length_app,dsum_app. cbn [length dsum]. lia.
Qed.
Lemma digit_price p (y:N) :
 (y mod 4=0 -> y<2*4^N.of_nat (S p) ->
 let w:=lowW y p in let h:=hOf p y in
 3*(valW w+offO p h)=y+sD w+2+h)%N.
Proof.
 intros M H w h. destruct (lin3e19_can.dec_val p y M H) as [D V].
 pose proof (T_rel w) as T. pose proof (Lp_Z p) as L. rewrite <-p4_Zr in L.
 fold h w in D,V. unfold offO,offR. cbn [isOdd levF].
 unfold hvO in V. destruct D as [D|D];rewrite D in V |- *;
   rewrite ?LpN_eq;cbn [N.eqb Pos.eqb];lia.
Qed.
Lemma count_packet p (y:N) :
 (y mod 4=0)%N -> (y<2*4^N.of_nat (S p))%N ->
 (Z.of_N y+6*Z.of_nat p+10<=2*p4 (S p)) ->
 let w:=lowW y p in let h:=hOf p y in
 let n:=(3+(3*N.to_nat (lin3e21_pass.s0N p-(valW w+offO p h))+2))%nat in
 Z.of_nat (lsLen (packetK (n,chW (N.to_nat h) w)))=
 4*Z.of_nat p+10+2*p4 (S p)-Z.of_N y.
Proof.
 intros M U A w h n.
 pose proof (digit_price p y M U) as V.
 destruct (lin3e19_can.dec_val p y M U) as [D _]. fold h w in D,V.
 pose proof (NF_lowW y p) as F. fold w in F.
 pose proof (lowW_length y p) as L. fold w in L.
 pose proof (lin3s7_cells.cellsW_sD w) as X. rewrite (nfrz_NF _ F),L in X.
 pose proof (lin3r14_win.sD_NF_bnd w F) as T. rewrite L in T.
 pose proof (p4_Lp p) as Q. rewrite packet_cells by (assumption || lia).
 rewrite L. unfold n, lin3e21_pass.s0N. rewrite LpN_eq. lia.
Qed.
