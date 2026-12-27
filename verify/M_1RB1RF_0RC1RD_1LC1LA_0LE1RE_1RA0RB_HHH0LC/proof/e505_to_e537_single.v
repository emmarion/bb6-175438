(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import c1_to_z09_cross d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e22_aend_to_aend e22_to_e122_dig e267_to_e581_range
 e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e28_to_e272_landing e30_to_e40_chk e35_to_e36_word e38_to_e772_index e39_to_w08_pow
 e503_to_e537_digit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e522_exact.
Import lin3e9_unit lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e35_wok lin3e503_price.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Local Opaque KR lin3e16_child.FF lin3r13_psi.psi.
Definition upper_land P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 1024=768 /\
 solvent y 4 80 (P-4).
Lemma recover_word P Y w (hb:bool) : NF w -> length w=P ->
 (Z.of_N (Tv w)+(if hb then 4^Z.of_nat (S P) else 0)=Y)%Z ->
 (0<=Y<2*4^Z.of_nat (S P))%Z /\
 Z.to_N Y mod 4=0 /\ lowW (Z.to_N Y) P=w.
Proof.
 intros F L E. set (M:=4^N.of_nat (S P)).
 assert (U:Tv w+4<=M) by (unfold M;rewrite <-L;apply Tv_ub).
 assert (T:Z.of_N M=(4^Z.of_nat (S P))%Z) by (unfold M;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 rewrite <-T in *. pose proof (lin3e22_climb.Tv_mod4 w) as D.
 assert (A:(0<=Y<2*Z.of_N M)%Z) by (destruct hb;lia).
 assert (R:Z.to_N Y mod M=Tv w).
 { symmetry. apply (N.mod_unique _ _ (if hb then 1 else 0));destruct hb;lia. }
 split;[exact A|]. split.
 - assert (V:M=4*4^N.of_nat P) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   pose proof (N.div_mod (Z.to_N Y) M ltac:(lia)).
   pose proof (N.div_mod (Tv w) 4 ltac:(lia)).
   symmetry. apply (N.mod_unique _ _ (4^N.of_nat P*(Z.to_N Y/M)+Tv w/4));[clear;lia|]. rewrite R in H. rewrite D in H0. revert H H0. generalize (Z.to_N Y/M) (Tv w/4). intros r t H H0. rewrite H,H0. rewrite V. clear;lia.
 - rewrite lin3r20_jumpc.lowW_mod. fold M. rewrite R,<-L. exact (lowW_Tv w F).
Qed.
Lemma make_word P Y :
 (0<=Y<2*4^Z.of_nat (S P))%Z -> Z.to_N Y mod 1024=768 ->
 exists hb:bool, (Z.of_N (Tv (lowW (Z.to_N Y) P))+
   (if hb then 4^Z.of_nat (S P) else 0)=Y)%Z.
Proof.
 intros B R. set (y:=Z.to_N Y) in *.
 assert (M:y mod 4=0).
 { pose proof (N.div_mod y 1024 ltac:(lia)). symmetry.
   apply (N.mod_unique _ _ (256*(y/1024)+192));lia. }
 pose proof (Tv_lowW y P) as T. rewrite M,N.add_0_r in T. rewrite T.
 set (a:=4^N.of_nat (S P)).
 assert (A:Z.of_N a=(4^Z.of_nat (S P))%Z) by (unfold a;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 assert (E:Z.of_N y=Y) by (unfold y;rewrite Z2N.id by (clear - B;lia);reflexivity).
 destruct (N.lt_ge_cases y a) as [L|L].
 - exists false. rewrite N.mod_small by (clear - B L a y;lia). clear - B E M R y;lia.
 - exists true. replace (y mod a) with (y-a);[(clear - A B E L M R a y; lia)|apply (N.mod_unique _ _ 1);(clear - A B L M R a y; lia)].
Qed.
End lin3e522_exact.

Module lin3e516_unit.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e503_back lin3e510_bottom lin3e15_inst lin3e40_w3
 lin3e269_suffix.
Local Open Scope N_scope.
Definition base3 := [lin3k_phi.pA;pD;pD;pD].
Lemma split_unit x h :
 (5<=h)%nat -> x<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++base3 /\ NF u /\ okW (u++base3) /\ Tv ((pD::u)++base3)=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/256) (h-4)).
 assert (E:lowW x h=u++base3).
 { replace h with (h-4+4)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 4).
   change (4^N.of_nat 5)%N with 1024. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++base3).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (u++base3)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 1024 ltac:(clear;lia)). symmetry. apply (N.mod_unique _ _ (256*(x/1024)+192));(clear - H H0 R;lia). }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';(clear - B H M R;lia)].
Qed.
Theorem third_landing P h c x :
 (5<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+0-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 WokG (AP P) (ucz3 lin3k_phi.pA) P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (split_unit x h ltac:(lia) X M O) as (u & E & F & A & T).
 set (out:=[lin3k_phi.pA;pD;pD;pD;pC]).
 assert (S0:okW (u++out)) by
   (apply (improve u base3 out eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ A) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 rewrite ordinary_tests in D by (apply NF_app;split;[exact F|repeat constructor]).
 rewrite ordinary_tests in G by (apply NF_app;split;[exact F|repeat constructor]).
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++base3)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++base3)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word (ucz3 lin3k_phi.pA) P h c (pD::u) _ _ _ _ (proj2 H) C _ J W (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+0-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++base3)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold base3,out in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+4)) as P1;pose proof (pow4_Lp (length u+5)) as P2;
   replace h with (S (length u+4)) in B by (clear - M W Y;lia);
   replace (length u+5)%nat with (S (length u+4)) in I by (clear;lia);rewrite LpN_S in I;(clear - B H I L M P1 W;lia).
Qed.
End lin3e516_unit.

Module lin3e522_four.
Import lin3k_phi lin3e9_inv lin3e15_inst lin3s7_blk lin3r20_jumpc lin3e15_psi lin3e15_cross lin3e15_ucls lin3e28_step lin3e28_merge lin3e101_hand
 lin3e503_price lin3e516_unit.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma base_price y k :
 okG (above_base y 4 k++base3) <-> solvent y 4 80 k.
Proof.
 pose proof (enough_iff y 4 80 k base3 eq_refl) as E.
 change (Z.of_N 80) with 80%Z in E. rewrite <-E.
 split.
 - intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C). rewrite C. reflexivity.
 - destruct (okGS _) as [[l s]|] eqn:C;[intro;exact (proj1 (okGS_ok _ _ _ C))|discriminate].
Qed.
Lemma four_out u : NF u -> okG (u++base3) ->
 okG (u++uvo (ucz3 lin3k_phi.pA)).
Proof.
 intros F G. change (uvo _) with (base3++[pC]). rewrite app_assoc.
 assert (Nf:NF (u++base3)) by (apply NF_app;split;[exact F|repeat constructor]).
 apply okW_okG. apply okW_snocC;[exact Nf|exact (okG_NF_okW _ G Nf)|].
 intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Lemma four_value u : NF u -> Ev (u++base3)=Z.of_N (Tv (u++base3)).
Proof.
 intro F. rewrite Ev_app by exact F. rewrite lin3s7_blk.Tv_app,N2Z.inj_add,N2Z.inj_mul. reflexivity.
Qed.
Lemma four_split y P : (4<=P)%nat -> y mod 1024=768 ->
 lowW y P=above_base y 4 (P-4)++base3.
Proof.
 intros H R. replace P with (4+(P-4))%nat at 1 by lia.
 rewrite base_split,(lin3r20_jumpc.lowW_mod y 4).
 change (4^N.of_nat 5) with 1024. rewrite R. reflexivity.
Qed.
Lemma four_join y P u : (4<=P)%nat -> y mod 4=0 ->
 lowW y P=u++base3 -> y mod 1024=768 /\ u=above_base y 4 (P-4).
Proof.
 intros H M E.
 assert (R:y mod 1024=768).
 { pose proof (Tv_lowW y 4) as T.
   change (4^N.of_nat 5) with 1024 in T.
   replace P with (P-4+4)%nat in E by lia. rewrite lowW_app in E.
   assert (A:lowW y 4=base3).
   { pose proof (f_equal (@length ps) E) as L.
     rewrite !length_app,!lowW_length in L. change (length base3) with 4%nat in L.
     assert (D:length u=(P-4)%nat) by lia.
     apply (f_equal (skipn (P-4))) in E.
     rewrite !skipn_app,lowW_length,D,Nat.sub_diag,!skipn_all2 in E
       by (rewrite ?lowW_length;lia).
     rewrite (skipn_all2 (n:=(P-4)%nat) u ltac:(lia)) in E. exact E. }
   rewrite A,M in T. change (Tv base3) with 768 in T. lia. }
 split;[exact R|]. rewrite (four_split _ _ H R) in E. symmetry. exact (app_inv_tail _ _ _ E).
Qed.
End lin3e522_four.

Module lin3e524_pass.
Import lin3e34_tr lin3e522_exact.
Local Open Scope Z_scope.
Definition allowedG P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ upper_land P (Z.to_N x)) (newL P r rs).
End lin3e524_pass.

Module lin3e505_cross.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e32_lv2 lin3e34_tr lin3e503_land.
Local Open Scope Z_scope.
Definition legal P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ full_land P (Z.to_N x)) (newL P r rs).
End lin3e505_cross.

Module lin3e516_merge.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e22_climb lin3e509_shift lin3e28_merge lin3e510_bottom
 lin3e511_test lin3e516_unit.
Local Open Scope N_scope.
Lemma third_shift x h :
 (5<=h)%nat -> 4*x+20<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 okb (lowW (4*x+20) (S h))=true /\ okb (lowW (4*(4*x+20)) (h+1))=true.
Proof.
 intros H B M O.
 destruct (split_unit x h H ltac:(lia) M O) as (u & E & F & _ & T).
 set (t:=[lin3k_phi.pA;pD;pD;pC;pC]).
 assert (NF0:NF (pD::u)) by (constructor;[reflexivity|exact F]).
 assert (NF1:NF ((pD::u)++t)) by (apply NF_app;split;[exact NF0|repeat constructor]).
 assert (V:okW ((pD::u)++t)).
 { rewrite E in O. apply (improve _ base3 t eq_refl eq_refl ltac:(vm_compute;split;congruence) NF0 O). }
 assert (J:length ((pD::u)++t)=S h).
 { pose proof (lowW_length x h) as A. rewrite E in A.
   rewrite length_app in A |- *. unfold base3,t in *. cbn [length] in A |- *. lia. }
 assert (I:Tv ((pD::u)++t)=4*x+20).
 { rewrite lin3s7_blk.Tv_app in T |- *.
   change (256*Tv (pD::u)+768=x) in T.
   change (1024*Tv (pD::u)+3092=4*x+20). lia. }
 assert (Q:lowW (4*x+20) (S h)=(pD::u)++t).
 { rewrite <-I,<-J. apply lowW_Tv. exact NF1. }
 rewrite <-Q in V,I. split.
 - destruct (ok_complete _ V) as (l & s & A). exact (okS_okb _ _ _ A).
 - pose proof (extra_ok _ _ [pD] ltac:(repeat constructor) ltac:(vm_compute;split;congruence) eq_refl I V) as A.
   change (okb (lowW (4*(4*x+20)+0) (S h+1))=true) in A.
   rewrite N.add_0_r in A.
   destruct (ok_complete _ (retain_ok _ (S h+1) (h+1) ltac:(lia) (okb_ok _ A))) as (l & s & D).
   exact (okS_okb _ _ _ D).
Qed.
Theorem third_merge P k h x :
 (5<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat k ->
 4*x+20<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 mwin false P k h (4^N.of_nat (S (S h))-(4*x+20))=true.
Proof.
 intros K D L B R O. destruct (third_shift x h ltac:(lia) B R O) as [G H].
 assert (F:4^N.of_nat k<=4^N.of_nat h) by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+20) in *. assert (A:0<v) by (unfold v;lia).
 assert (Z:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-5)*4) by (unfold v in *;lia).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by lia;symmetry;apply N.mod_small;lia).
 unfold lin3e28_crit.crB4. rewrite G,H,Z,N.div_small by lia.
 pose proof (Tv_lowW v (S h)) as U. fold M in U. rewrite (N.mod_small v M) in U by lia.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq. fold M.
 repeat split;try reflexivity;lia.
Qed.
End lin3e516_merge.

Module lin3e537_single.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit Znumtheory lin3e17_abs lin3e503_price lin3e522_exact lin3e15_psi lin3e15_ucls lin3e39_ncfz
 lin3e537_digit.
Local Open Scope N_scope.
Lemma one_value u : NF u -> Ev (u++[pB])=Z.of_N (Tv (u++[pB])).
Proof. intro F. apply Ev_NF. apply NF_app. split;[exact F|repeat constructor]. Qed.
Lemma one_word P Y :
 (0<=Y<2*4^Z.of_nat (S P))%Z -> Z.to_N Y mod 16=8 ->
 exists hb:bool, (Z.of_N (Tv (lowW (Z.to_N Y) P))+
   (if hb then 4^Z.of_nat (S P) else 0)=Y)%Z.
Proof.
 intros B R. set (y:=Z.to_N Y) in *.
 assert (M:y mod 4=0).
 { pose proof (N.div_mod y 16 ltac:(lia)). symmetry.
   apply (N.mod_unique _ _ (4*(y/16)+2));lia. }
 pose proof (Tv_lowW y P) as T. rewrite M,N.add_0_r in T. rewrite T.
 set (a:=4^N.of_nat (S P)).
 assert (A:Z.of_N a=(4^Z.of_nat (S P))%Z) by (unfold a;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 assert (E:Z.of_N y=Y) by (unfold y;rewrite Z2N.id by (clear - B;lia);reflexivity).
 destruct (N.lt_ge_cases y a) as [L|L].
 - exists false. rewrite N.mod_small by (clear - B L a y;lia). clear - B E M R y;lia.
 - exists true. replace (y mod a) with (y-a);[(clear - A B E L M R a y;lia)|apply (N.mod_unique _ _ 1);(clear - A B L M R a y;lia)].
Qed.
Theorem single_iff P r : (1<=P)%nat ->
 (LandG ucb3 P r <-> single_land P r).
Proof.
 intro H. unfold single_land. cbv zeta.
 split.
 - intros (u & hb & A & B & F & L & I & O & E).
   change (9*N.of_nat P+108+3<=r) in B.
   change (length (u++[pB])=P) in L.
   change (okG (u++[pB])) in I.
   change (Ev (u++[pB])+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z in E.
   rewrite one_value in E by exact F.
   assert (Nf:NF (u++[pB])) by (apply NF_app;split;[exact F|repeat constructor]).
   destruct (recover_word P _ _ hb Nf L E) as (C & M & D).
   destruct (one_join _ _ _ H M D) as [R W].
   rewrite W in I. split;[exact A|]. split;[lia|]. exact (conj C (conj R (proj1 (one_price _ _) I))).
 - intros (A & B & C & R & V).
   set (y:=Z.to_N (Y1 P r)) in *. set (u:=above_base y 1 (P-1)).
   pose proof (one_split y P H R) as E. fold u in E.
   assert (F:NF u) by (apply (NF_app_inv _ [pB]);rewrite <-E;apply NF_lowW).
   pose proof (proj2 (one_price _ _) V) as I. fold u in I.
   destruct (one_word _ _ C R) as [hb J]. fold y in J. rewrite E in J.
   exists u,hb. refine (conj A (conj _ (conj F (conj _ (conj I (conj (one_out _ _ I) _)))))).
   + change (9*N.of_nat P+108+3<=r). lia.
   + change (length (u++[pB])=P). rewrite <-E. apply lowW_length.
   + change (Ev (u++[pB])+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z.
     rewrite one_value by exact F. exact J.
Qed.
End lin3e537_single.
