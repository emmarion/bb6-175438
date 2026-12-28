(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e272_to_e424_suffix e28_to_e28_merge
 e28_to_xs8_can e35_to_e702_origin e424_to_e580_sound e9_to_e16_pi.
From L3 Require lin3e575_freeze.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e482_checkwin.
(* okS returns the slack s with valW + s + 1 = LpN.
   Since 3 valW = Tv + sD and 3 LpN + 1 is the next power of four,
   the room test on Tv needs only s and the digit correction sD. *)
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e19_can lin3e28_cert.
Definition wordRoom w c :=
  match okS w with Some (_,s) => c+3 <=? 3*s+sD w | None => false end.
Lemma wordRoom_eq w c : wordRoom w c =
  (okb w && (Tv w+c+7 <=? 4^N.of_nat (S (length w))))%bool.
Proof.
  unfold wordRoom. destruct (okS w) as [[l s]|] eqn:E.
  - rewrite (lin3e35_mwin.okS_okb _ _ _ E). cbn [andb].
    destruct (okS_ok _ _ _ E) as (_ & B & C).
    pose proof (T_rel w). pose proof (lin3e0_fastphi.LpN_q (length w)).
    destruct (N.leb_spec (c+3) (3*s+sD w)); symmetry; [apply N.leb_le|apply N.leb_gt]; lia.
  - destruct (okb w) eqn:A; [|reflexivity].
    destruct (lin3e503_back.ok_complete _ (okb_ok _ A)) as (l & s & H). congruence.
Qed.
Definition thirdRoom c (w:list ps) :=
  match w with y::v => wordRoom (lin3e19_head.rpu (plo y) v ++ [pDp]) c | [] => false end.
Lemma thirdRoom_eq c w : thirdRoom c w = w3B c w.
Proof. destruct w; [reflexivity|apply wordRoom_eq]. Qed.
(* Read each window from low to high once. *)
Definition wquick (n:N) (k0 j k : nat) (y : N) : bool :=
  let M := p4 (S j) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k0 && Nat.leb k0 j && (N.of_nat (2 * k0 + j + 2)<=?n) && (8 * n + 7 <=? p4 k0)
  && wordRoom (lin3c7_cross.lowWL ea j) (4*n) && wordRoom (lin3c7_cross.lowWL eb j) (8*n)
  && (if y mod 4 =? 3 then
        let w := lin3c7_cross.lowWL ((y+1) mod M) j in wordRoom w (4*n) && head1B k w (8*n)
      else
        (y mod 256 =? 189) && Nat.leb 3 j && wordRoom (lin3c7_cross.lowWL ((y+3) mod M) j) (4*n)
        && thirdRoom (4*n) (lin3c7_cross.lowWL (y-1) j)).
Lemma numeric_width n k j t y : winC n k j t y=wquick (N.of_nat n) k j t y.
Proof.
 unfold winC,wquick. cbv zeta. rewrite !wordRoom_eq, thirdRoom_eq, !lin3c7_cross.lowWL_eq, !lowW_length.
 replace (Nat.leb (2*k+j+2) n) with (N.of_nat (2*k+j+2)<=?N.of_nat n).
 - reflexivity.
 - destruct (Nat.leb _ _) eqn:A;symmetry.
   + apply Nat.leb_le in A. symmetry. apply N.leb_le. lia.
   + apply Nat.leb_gt in A. symmetry. apply N.leb_gt. lia.
Qed.
End lin3e482_checkwin.

Module lin3e510_bottom.
Import Arith List Lia NArith ZArith Bool Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_base lin3e503_back lin3e19_head
 lin3e22_climb lin3e28_cert ListNotations.
Local Open Scope N_scope.
Lemma end_c v b : lastb b (v++[lin3k_phi.pA])=0%nat.
Proof. revert b. induction v as [|x v IH];intro b;[reflexivity|apply IH]. Qed.
Lemma swapped y h c :
 (2<=h)%nat -> y mod 256=189 -> y<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW a h) -> a+c+7<=M ->
 w3B c (lowW (y-1) h)=true.
Proof.
 intros H R B M a O V.
 pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite R in D.
 assert (D4:(y-1) mod 4=0) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));lia).
 assert (D16:(y-1) mod 16=12) by (symmetry;apply (N.mod_unique _ _ (16*(y/256)+11));(clear - D M R; lia)).
 destruct h as [|h];[(clear - H;lia)|].
 assert (A:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y-1) (S h)) with (pairOf (((y-1)/4^N.of_nat (S h)) mod 4)::lowW (y-1) h).
 rewrite N.div_small by (clear - A B D R; lia). change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y-1) h).
 assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y-1).
 { pose proof (Tv_lowW (y-1) h) as E. rewrite D4,N.add_0_r,N.mod_small in E by (clear - B;lia). exact E. }
 assert (C:lastb 1 v=0%nat).
 { unfold v. replace h with (h-1+1)%nat at 1 by (clear - D H R; lia). rewrite lowW_app,(lowW_mod (y-1) 1).
   change (4^N.of_nat 2) with 16. rewrite D16. change (lowW 12 1) with [lin3k_phi.pA]. apply end_c. }
 pose proof (Tv_rp v 1%nat F ltac:(clear;lia)) as U.
 rewrite L,T,rpf_split,C in U.
 change (Tv (rpu 1 v++[pC])+2*(y-1)+4=4*4^N.of_nat (S h)) in U.
 set (u:=rpu 1 v) in *.
 assert (J:length u=h) by (unfold u;rewrite rpu_length;exact L).
 assert (G:NF u) by apply NF_rpu.
 assert (X:a=Tv (u++[pC])) by (unfold a;(clear - A B D M R U u; lia)).
 rewrite X in O,V. replace (S h) with (length (u++[pC])) in O by (rewrite length_app,J;cbn;(clear;lia)).
 rewrite lowW_Tv in O by (apply NF_app;split;[exact G|repeat constructor]).
 pose proof (improve u [pC] [pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) G O) as W.
 destruct (ok_complete _ W) as (l & s & E).
 change (okb (u++[pDp]) && (Tv (u++[pDp])+c+7<=?4^N.of_nat (S (length (u++[pDp]))))=true)%bool.
 rewrite (okS_okb _ _ _ E). cbn [andb]. apply N.leb_le.
 rewrite length_app,J. cbn [length]. rewrite Nat.add_1_r. fold M.
 rewrite Tv_app in V |- *. cbn [Tv length tdg] in V |- *. clear - M V u;lia.
Qed.
End lin3e510_bottom.

Module lin3e510_cert.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_base lin3e503_back lin3e22_climb lin3e510_bottom lin3e482_checkwin lin3e28_cert.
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
 { apply (lin3e28_merge.short_word _ _ _ L). rewrite lowW_Tv by (apply NF_app;split;[exact F|repeat constructor]). exact A. }
 destruct (ok_complete _ T) as (l & s & X). exact (okS_okb _ _ _ X).
Qed.
(** the checks that wquick and the gates share: sizes, the companion a and its next word *)
Definition framed (n:N) (k h:nat) (y:N) : bool :=
  let M := 4^N.of_nat (S h) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k && Nat.leb k h && (N.of_nat (2 * k + h + 2)<=?n) && (8 * n + 7 <=? 4^N.of_nat k)
  && (okb (lowW ea h) && (Tv (lowW ea h) + 4*n+7 <=? 4^N.of_nat (S h))) && (okb (lowW eb h) && (Tv (lowW eb h) + 8*n+7 <=? 4^N.of_nat (S h))).
Lemma framed_ok n k h y c :
 (1<=k<=h)%nat -> N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> c<=3 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 -> okW (lowW a h) ->
 framed n k h y=true /\ (y+c) mod M=y+c /\ Tv (lowW (y+c) h)+4*n+7<=M.
Proof.
 intros K J S0 L U C M a A F. fold M in U.
 assert (B:a+2*y+2=M) by (unfold a;clear - L U;lia).
 assert (X:(4*a+8) mod M=M-8*y) by (symmetry;apply (N.mod_unique _ _ 3);clear - B L U;lia).
 pose proof (second_ok a h A ltac:(fold M;clear - B;lia) F) as Q.
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb. pose proof (Tv_lowW (y+c) h) as Ty.
 fold M in Ta,Tb,Ty. rewrite X in Tb. rewrite (N.mod_small a M) in Ta by (clear - B;lia).
 assert (M3:(y+c) mod M=y+c) by (apply N.mod_small;clear - L U C;lia). rewrite M3 in Ty.
 split;[|split;[exact M3|clear - Ty L U C;lia]].
 unfold framed. cbv zeta. fold M. rewrite (N.mod_small (2*y+2) M) by (clear - L U;lia). fold a.
 rewrite (N.mod_small a M) by (clear - B;lia). unfold M. rewrite <-(lowW_mod (4*a+8) h), (okW_okb _ F), Q. fold M.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. clear - Ta Tb K J S0 B L U. repeat split;try reflexivity;lia.
Qed.
Lemma mod64_4 x r : x mod 64=4*r -> x mod 4=0.
Proof. intro R. pose proof (N.div_mod x 64 ltac:(clear;lia)) as D. symmetry;apply (N.mod_unique _ _ (16*(x/64)+r));lia. Qed.
Lemma quarter y h : 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 -> (4^N.of_nat (S h)-(2*y+2)) mod 4=0 /\ y mod 4=3.
Proof.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. intros U R. pose proof (N.div_mod (y+1) 4 ltac:(clear;lia)) as D. rewrite R in D.
 split;symmetry;[apply (N.mod_unique _ _ (4^N.of_nat h-2*((y+1)/4)))|apply (N.mod_unique _ _ ((y+1)/4-1))];clear - U D;lia.
Qed.
(** y+1 a multiple of 4: any test T of y+1 beside the head check *)
Lemma quarter_gate (T:N->bool) e n k h y :
 (1<=k<=h)%nat -> N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in okW (lowW (M-(2*y+2)) h) ->
 T (y+1)=true -> head1B e (lowW (y+1) h) (8*n)=true ->
 (framed n k h y && (y mod 4=?3) && T ((y+1) mod M) && head1B e (lowW ((y+1) mod M) h) (8*n))%bool=true.
Proof.
 intros K J S0 L U R M F G W. destruct (quarter y h U R) as [A Y].
 destruct (framed_ok n k h y 1 K J S0 L U ltac:(clear;lia) A F) as (P & E & _). fold M in E. rewrite P,E,Y,G,W. reflexivity.
Qed.
Lemma quarter_quick e n k h y :
 (1<=k<=h)%nat -> N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 okW (lowW (4^N.of_nat (S h)-(2*y+2)) h) -> okW (lowW (y+1) h) -> head1B e (lowW (y+1) h) (8*n)=true ->
 wquick n k h e y=true.
Proof.
 intros K J S0 L U R F G W. destruct (quarter y h U R) as [A Y].
 destruct (framed_ok n k h y 1 K J S0 L U ltac:(clear;lia) A F) as (P & E & V).
 unfold wquick. unfold framed in P. cbv zeta in *. rewrite !wordRoom_eq, thirdRoom_eq, !lin3c7_cross.lowWL_eq, !lowW_length, P,Y. change (3=?3) with true. cbv iota.
 rewrite E,W,(okW_okb _ G),(proj2 (N.leb_le _ _) V). reflexivity.
Qed.
Theorem by_prices n k h y :
 (1<=k<=h)%nat -> (3<=h)%nat ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> y mod 256=189 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW (y+3) h) -> okW (lowW a h) ->
 wquick n k h 0 y=true.
Proof.
 intros K H J S0 L U R M a G F.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity). fold M in U.
 pose proof (N.div_mod y 256 ltac:(clear;lia)) as D. rewrite R in D.
 assert (Y:y mod 4=1) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));clear - D;lia).
 assert (A:a mod 4=0) by (symmetry;apply (N.mod_unique _ _ (4^N.of_nat h-128*(y/256)-95));unfold a;clear - D E U;lia).
 pose proof (swapped y h (4*n) ltac:(clear - H;lia) R ltac:(clear - U E;lia) F ltac:(fold M;clear - U L;lia)) as W.
 destruct (framed_ok n k h y 3 K J S0 L U ltac:(clear;lia) A F) as (P & Z & V).
 unfold wquick. unfold framed in P. cbv zeta in *. rewrite !wordRoom_eq, thirdRoom_eq, !lin3c7_cross.lowWL_eq, !lowW_length, P,Y,R. change (1=?3) with false. cbv iota.
 rewrite Z,W,(okW_okb _ G),(proj2 (N.leb_le _ _) V),(proj2 (Nat.leb_le 3 h) H). reflexivity.
Qed.
End lin3e510_cert.

Module lin3e512_cert.
Import lin3s7_blk lin3e510_cert lin3e482_checkwin lin3e512_head.
Theorem higher_prices n k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=n ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 1024=256 ->
 okW (lowW (y+1) h) -> okW (lowW a h) -> okW (lowW (a-12) h) ->
 wquick n k h 3 y=true.
Proof.
 intros K H N0 J S0 L U R M a D G F G2.
 exact (quarter_quick 3 n k h y K J S0 L U R F G
  (carry_head y h (8*n) H R ltac:(rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - U L;lia) D G2 ltac:(clear - U L;lia) ltac:(clear - N0;lia))).
Qed.
End lin3e512_cert.

Module lin3e511_test.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_base lin3e503_back lin3e22_climb lin3e28_merge.
Lemma extra_ok x h t :
 NF t -> more (okGS nil) (okGS t) -> okS t=okGS t ->
 Tv (lowW x h)=x -> okW (lowW x h) ->
 okb (lowW (4^N.of_nat (length t)*x+Tv t) (h+length t))=true.
Proof.
 intros F M A V O. set (u:=lowW x h) in *.
 assert (G:NF u) by apply NF_lowW.
 assert (B:okW (u++t)).
 { apply (improve u nil t eq_refl A M G). rewrite app_nil_r. exact O. }
 replace (4^N.of_nat (length t)*x+Tv t) with (Tv (u++t))
   by (rewrite lin3s7_blk.Tv_app,V;reflexivity).
 replace (h+length t)%nat with (length (u++t)) by
   (rewrite length_app;unfold u;rewrite lowW_length;reflexivity).
 rewrite lowW_Tv by (apply NF_app;auto).
 destruct (ok_complete _ B) as (l & s & E). exact (okS_okb _ _ _ E).
Qed.
(* A number x with the last digits w, read behind one more digit pD. *)
Lemma split_end w x h :
 (length w<h)%nat -> NF w -> x<4^N.of_nat h -> x mod 4^N.of_nat (S (length w))=Tv w -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++w /\ NF u /\ okW (u++w) /\ Tv ((pD::u)++w)=x.
Proof.
 intros H F B R O. destruct h as [|h];[lia|]. set (u:=lowW (x/4^N.of_nat (length w)) (h-length w)).
 assert (E:lowW x h=u++w).
 { replace h with (h-length w+length w)%nat at 1 by (clear - H;lia). rewrite lowW_app,(lowW_mod x (length w)),R,lowW_Tv by exact F. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++w) by (cbn [lowW];rewrite N.div_small by exact B;rewrite E;reflexivity).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[rewrite T in O;exact (proj1 O)|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { rewrite <-(Tv_mod4 w),<-R,Nat2N.inj_succ,N.pow_succ_r',N.Div0.mod_mul_r,N.mul_comm,N.Div0.mod_add,N.Div0.mod_mod. reflexivity. }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';(clear - B;lia)].
Qed.
(* The digits w may be replaced by t, one digit longer, when x becomes 4*(x+e). *)
Definition follows w t e := NF w /\ NF t /\ length t=S (length w) /\ Tv t=4*Tv w+4*e /\ okS w=okGS w /\ okS t=okGS t /\ more (okGS w) (okGS t).
Lemma follow_ok w t e x h : follows w t e ->
 (length w<h)%nat -> 4*x+4*e<4^N.of_nat h -> x mod 4^N.of_nat (S (length w))=Tv w -> okW (lowW x h) ->
 okb (lowW (4*x+4*e) (S h))=true /\ okb (lowW (4*(4*x+4*e)) (h+1))=true.
Proof.
 intros (Fw & Ft & L & Vt & Ow & Ot & D) H B M O. destruct (split_end w x h H Fw ltac:(clear - B;lia) M O) as (u & E & F & _ & T).
 assert (NF0:NF (pD::u)) by (constructor;[reflexivity|exact F]).
 assert (V:okW ((pD::u)++t)) by (rewrite E in O;exact (improve _ w t Ow Ot D NF0 O)).
 assert (J:length ((pD::u)++t)=S h).
 { pose proof (lowW_length x h) as A. rewrite E in A. rewrite length_app in A |- *. clear - A L;lia. }
 assert (I:Tv ((pD::u)++t)=4*x+4*e).
 { rewrite lin3s7_blk.Tv_app in T |- *. rewrite L,Vt,Nat2N.inj_succ,N.pow_succ_r'. clear - T;lia. }
 assert (Q:lowW (4*x+4*e) (S h)=(pD::u)++t) by (rewrite <-I,<-J;apply lowW_Tv,NF_app;split;assumption).
 rewrite <-Q in V,I. split.
 - destruct (ok_complete _ V) as (l & s & A). exact (okS_okb _ _ _ A).
 - pose proof (extra_ok _ _ [pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl I V) as A.
   change (okb (lowW (4*(4*x+4*e)+0) (S h+1))=true) in A. rewrite N.add_0_r in A.
   destruct (ok_complete _ (short_word (S h+1) (h+1) _ ltac:(clear;lia) (okb_ok _ A))) as (l & s & G). exact (okS_okb _ _ _ G).
Qed.
Theorem follow_merge w t e P k h x : follows w t e -> 0<e ->
 (2<=k<=h /\ length w<h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+4*e<4^N.of_nat h -> x mod 4^N.of_nat (S (length w))=Tv w -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+4*e))=true.
Proof.
 intros S0 Z0 [K K0] D L B R O. destruct (follow_ok w t e x h S0 K0 B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+4*e) in *. assert (A:0<v) by (clear - Z0 v;lia).
 assert (Z:(M-v) mod 4=0) by (replace (M-v) with ((4^N.of_nat (S h)-x-e)*4) by (clear - E v;lia);apply N.Div0.mod_mul).
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by (clear - A B E W;lia);symmetry;apply N.mod_small;(clear - B E W;lia)).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by (clear - B v;lia).
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by (clear - B E W;lia).
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;clear - K D L B E W F U;lia.
Qed.
Lemma follows_upper : follows [pB;pD;pD] [pB;pD;pD;pC] 1.
Proof. repeat split;try reflexivity;try (repeat constructor);vm_compute;discriminate. Qed.
End lin3e511_test.

Module lin3e511_win.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e503_back lin3e12_unit2 lin3e12_inv2 lin3e35_wok lin3e38_win lin3e503_base
 lin3e511_test.
Theorem landing_upper P h c x :
 (4<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+4-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 Wok2 P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (split_end [pB;pD;pD] x h ltac:(cbn [length];lia) ltac:(repeat constructor) X M O) as (u & E & F & A & T). change (lowW x h=wNF (pD::u)) in E. change (Tv (wNF (pD::u))=x) in T.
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
Import lin3s7_blk lin3e510_cert lin3e531_head lin3e581_pair lin3e424_gate lin3e580_gate lin3e580_sound.
Theorem both_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 N.of_nat (2*k+h+2)<=N.of_nat n -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> ((y+1) mod 64=44 \/ (y+1) mod 64=12) ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+5) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 allGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a D G F G2.
 assert (G0:(lin3e424_suffix.adB n h (y+1) || lin3e580_suffix.cdB n h (y+1))%bool=true).
 { apply orb_true_iff,both_tests;try assumption;[clear - H;lia|clear - U L;lia]. }
 assert (R:(y+1) mod 4=0) by (destruct R0 as [E|E];[exact (mod64_4 _ 11 E)|exact (mod64_4 _ 3 E)]).
 pose proof (quarter_gate ((fun x=>lin3e424_suffix.adB n h x || lin3e580_suffix.cdB n h x)%bool) 0 (N.of_nat n) k h y K J S0 L U R F G0
  (fresh_head y h (8*N.of_nat n) H R ltac:(rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - U L;lia) D G2 ltac:(clear - U L;lia) ltac:(clear - N0;lia))) as P.
 unfold allGate,adGate,cdGate. replace (2*N.of_nat k+N.of_nat h+2) with (N.of_nat (2*k+h+2)) by (clear;lia). apply orb_true_iff. right.
 rewrite <-andb_orb_distrib_l,<-andb_orb_distrib_r. exact P.
Qed.
End lin3e581_prices.

Module lin3e531_cert.
Import lin3s7_blk lin3e510_cert lin3e482_checkwin lin3e531_head.
Theorem fresh_prices n k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=n ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+1) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 wquick n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R M a D G F G2.
 exact (quarter_quick 0 n k h y K J S0 L U R F G
  (fresh_head y h (8*n) H R ltac:(rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - U L;lia) D G2 ltac:(clear - U L;lia) ltac:(clear - N0;lia))).
Qed.
End lin3e531_cert.

Module lin3e575_prices.
Import lin3s7_blk lin3e510_cert lin3e531_head lin3e272_suffix lin3e272_gate lin3e575_freeze.
Theorem frozen_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 N.of_nat (2*k+h+2)<=N.of_nat n -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 64=28 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+5) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 frozenGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a D G F G2.
 assert (G0:freezeB n h (y+1)=true) by (apply frozen_test;try assumption;[clear - H;lia|clear - U L;lia]).
 assert (R:(y+1) mod 4=0) by (exact (mod64_4 _ 7 R0)).
 pose proof (quarter_gate (freezeB n h) 0 (N.of_nat n) k h y K J S0 L U R F G0
  (fresh_head y h (8*N.of_nat n) H R ltac:(rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - U L;lia) D G2 ltac:(clear - U L;lia) ltac:(clear - N0;lia))) as P.
 unfold frozenGate. replace (2*N.of_nat k+N.of_nat h+2) with (N.of_nat (2*k+h+2)) by (clear;lia). exact P.
Qed.
End lin3e575_prices.
