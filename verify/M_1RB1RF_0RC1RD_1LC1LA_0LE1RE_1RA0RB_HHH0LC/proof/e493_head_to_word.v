(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From BusyCoq Require TM.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e26_to_e485_digits e35_to_e36_word e485_to_e497_words e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e493_head.
Import lin3s7_blk lin3r20_jumpc lin3e485_slack.
Local Open Scope N_scope. Local Open Scope bool_scope.
Definition coeff (j:nat) := 8235072*1021^N.of_nat (j-2).
Definition target j d := coeff j + 20*4^N.of_nat d.
Definition safe_top p := exists x y w,p=x::y::w /\ tdg x<=2 /\ tdg y<=2.
Definition prefix_ok j d q p :=
 (7<=q<=11)%nat /\ length p=(d+q-2)%nat /\ NF p /\ safe_top p /\ loss p<=64 /\
 exists c, 15*Tv p+32+c*4^N.of_nat (S (length p))=target j d.
Definition top_b p := match p with
 | x::y::_ => (tdg x<=?2) && (tdg y<=?2)
 | _ => false end.
Definition try_width j d q :=
 let n:=(d+q-2)%nat in let v:=(target j d-32)/15 in
 let M:=4^N.of_nat (S n) in let p:=lowW v n in
 top_b p && (loss p<=?64) && (15*Tv p+32+15*(v/M)*M =? target j d).
Lemma try_sound j d q : (7<=q<=11)%nat -> try_width j d q=true ->
 exists p,prefix_ok j d q p.
Proof.
 intros Q T. unfold try_width in T. cbv zeta in T.
 set (n:=(d+q-2)%nat) in *. set (v:=(target j d-32)/15) in *.
 set (p:=lowW v n) in *. assert (L:length p=n) by apply lowW_length.
 exists p. rewrite !andb_true_iff,N.leb_le,N.eqb_eq in T. destruct T as ((A & B) & C).
 unfold prefix_ok. split;[exact Q|]. split;[exact L|]. split;[apply NF_lowW|].
 split.
 - destruct p as [|x [|y w]];try discriminate. exists x,y,w. split;[reflexivity|].
   unfold top_b in A. rewrite andb_true_iff,!N.leb_le in A. exact A.
 - split;[exact B|]. rewrite L. eexists. exact C.
Qed.
Definition cut j := (5*j+2)%nat.
Definition bottom j := lowW ((target j (cut j)-32)/15) (cut j).
Definition base_test j :=
 (loss (bottom j)<=?64) && (15*Tv (bottom j)+32 =? target j (cut j)).
Definition small_test j :=
 base_test j && forallb (fun d=>existsb (try_width j d) (seq 7 5)) (seq 0 (cut j)).
End lin3e493_head.

Module lin3e493_slack.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e485_slack lin3e35_wok lin3e493_head.
Lemma prefix_slack p t l s : NF p -> safe_top p -> loss p<=s -> okS t=Some(l,s) ->
 exists l' s', okS (p++t)=Some(l',s') /\ LpN (length (p++t)-1)<=s'+1.
Proof.
 intros F (x & y & w & -> & X & Y) V T.
 set (v:=y::w) in *. clearbody v.
 inversion F as [|? ? H U];subst.
 assert (M:loss v<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (b & a & R & _).
 pose proof (okS_len _ _ _ R) as Len.
 cbn [app length]. replace (S (length (v++t))-1)%nat with (length (v++t)) by lia.
 destruct x;try discriminate;try (exfalso;cbn [tdg] in X;lia).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
Lemma enough_alt t l s m : okS t=Some(l,s) -> (3<=m)%nat ->
 exists a b, okS (altT t m)=Some(a,b) /\ 64<=b.
Proof.
 intros T M. destruct m as [|[|[|m]]];try lia.
 destruct (okS_alt _ _ _ T m) as (v & E & V).
 pose proof (LpN_pos (length (altT t m))).
 cbn [altT okS]. rewrite E. eexists _,_. split;[reflexivity|lia].
Qed.
Definition body p m t := p ++ altT t m.
Definition digit p m := body p m [pB;pD].
Lemma plen j d q p m t : prefix_ok j d q p ->
 length (body p m t)=(d+q-2+(2*m+length t))%nat.
Proof. intros (_ & L & _). unfold body. rewrite length_app,L,altT_len. reflexivity. Qed.
Lemma accept_body j d q p m t l s :
 prefix_ok j d q p -> (3<=m)%nat -> okS t=Some(l,s) ->
 exists a b, okS (body p m t)=Some(a,b) /\ LpN (length (body p m t)-1)<=b+1.
Proof.
 intros (_ & _ & F & G & U & _) M T.
 destruct (enough_alt _ _ _ m T M) as (x & y & A & B).
 exact (prefix_slack p (altT t m) x y F G ltac:(lia) A).
Qed.
End lin3e493_slack.

Module lin3e493_tail.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e485_slack lin3e493_head.
Lemma supported j : (2<=j<=9)%nat -> small_test j=true.
Proof.
 intro J. assert (A:forallb small_test (seq 2 8)=true) by ((lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end)).
 rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
Lemma extend_head j n : base_test j=true ->
 let p:=repeat pC n++bottom j in
 length p=(n+cut j)%nat /\ NF p /\ loss p<=64 /\ 15*Tv p+32=target j (n+cut j).
Proof.
 intro B. unfold base_test in B. rewrite andb_true_iff,N.leb_le,N.eqb_eq in B.
 induction n as [|n IH].
 - split;[apply lowW_length|]. split;[apply NF_lowW|exact B].
 - cbv zeta in IH |- *. destruct IH as (L & F & U & E).
   change (repeat pC (S n)++bottom j) with (pC::(repeat pC n++bottom j)).
   split;[cbn [length];lia|]. split;[constructor;[reflexivity|exact F]|].
   split;[exact U|]. cbn [Tv tdg]. rewrite L.
   change (S n+cut j)%nat with (S (n+cut j)). unfold target in *.
   rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Theorem widths j d : small_test j=true -> exists q p,prefix_ok j d q p.
Proof.
 intro A. unfold small_test in A. rewrite andb_true_iff,forallb_forall in A.
 destruct A as [B T]. destruct (lt_dec d (cut j)) as [D|D].
 - specialize (T d ltac:(apply in_seq;lia)). apply existsb_exists in T.
   destruct T as (q & Q & V). apply in_seq in Q. exists q. apply try_sound;[lia|exact V].
 - set (n:=(d-cut j)%nat). replace d with (n+cut j)%nat by (unfold n;lia).
   destruct (extend_head j n B) as (L & F & U & E).
   set (p:=repeat pC n++bottom j) in *.
   exists 7%nat,(repeat pD 5++p). unfold prefix_ok.
   split;[lia|]. split;[rewrite length_app,repeat_length;lia|].
   split;[apply NF_app;split;[repeat constructor|exact F]|].
   split;[eexists _,_,_;split;[reflexivity|split;vm_compute;congruence]|].
   split;[exact U|]. exists 0. cbn [Tv tdg repeat app N.mul_0_l N.add_0_l]. now rewrite N.add_0_r.
Qed.
End lin3e493_tail.

Module lin3e493_word.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e92_wok lin3e35_mwin lin3e35_wok lin3e493_head lin3e493_slack.
Definition winX p m := body p m [pB;pC;lin3k_phi.pA].
Definition winT p m := body p m [pB;pB;pD].
Lemma body_tail p m t :
 body p m t=(p++altT [] m)++t.
Proof.
 unfold body. rewrite <-app_assoc,altT_app. reflexivity.
Qed.
Lemma win_values p m :
 Tv (winX p m)=4*Tv (digit p m)+28 /\
 Tv (winT p m)=Tv (winX p m)+4 /\ Tv (winT p m) mod 64=32.
Proof.
 unfold winX,winT,digit. rewrite !body_tail,!(lin3e92_wok.Tv_app (p++altT [] m)).
 set (a:=Tv (p++altT [] m)).
 change (a*64+156=4*(a*16+32)+28 /\ a*64+160=a*64+156+4 /\ (a*64+160) mod 64=32).
 split;[lia|]. split;[lia|]. rewrite N.add_comm,N.Div0.mod_add. reflexivity.
Qed.
Lemma win_form p m t : NF p -> NF t -> NF (body p m t).
Proof.
 intros F H. apply NF_app. split;[exact F|apply altT_NF;exact H].
Qed.
Lemma win_top p m h : safe_top p -> length (winX p m)=S h ->
 Tv (winX p m)+4^N.of_nat (S h)<=4^N.of_nat (S (S h)) /\
 (Tv (winX p m)/4^N.of_nat h) mod 4<>3.
Proof.
 intros H L. destruct H as (x & y & w & E & X & Y).
 unfold winX,body in *. rewrite E in L |- *.
 set (v:=w++altT [pB;pC;lin3k_phi.pA] m) in *.
 change (S (S (length v))=S h) in L.
 assert (A:S (length v)=h) by lia.
 pose proof (Tv_ub v) as V. rewrite A in V.
 change (Tv (x::y::v)+4^N.of_nat (S h)<=4^N.of_nat (S (S h)) /\
 (Tv (x::y::v)/4^N.of_nat h) mod 4<>3).
 cbn [Tv length]. rewrite A.
 rewrite !Nat2N.inj_succ,!N.pow_succ_r'.
 set (u:=4^N.of_nat h) in *.
 assert (D:tdg x*(4*u)+(tdg y*u+Tv v)=(tdg y+tdg x*4)*u+Tv v) by ring.
 rewrite D. split;[nia|].
 replace (((tdg y+tdg x*4)*u+Tv v)/u) with (tdg y+tdg x*4).
 - rewrite N.Div0.mod_add,N.mod_small by lia. lia.
 - apply (N.div_unique _ _ _ (Tv v));[lia|ring].
Qed.
Lemma window_accept j d q p m h : prefix_ok j d q p -> (3<=m)%nat -> length (winX p m)=S h ->
 okb (lowW (Tv (winT p m)) (S h))=true /\
 okb (lowW (4*Tv (winX p m)) (h+1))=true.
Proof.
 intros P M L. pose proof (proj1 (proj2 (proj2 P))) as D. assert (T:length (winT p m)=S h)
   by (rewrite <-L;unfold winT,winX;unfold body;rewrite !length_app,!altT_len;reflexivity).
 assert (C:forall t l s,okS t=Some(l,s) -> 4<=s ->
   exists a b, okS (body p m t)=Some(a,b)).
 { intros t l s R B. destruct (accept_body _ _ _ _ _ _ _ _ P M R) as (a & b & U & _). now exists a,b. }
 split.
 - rewrite <-T,lowW_Tv by (apply win_form;[exact D|repeat constructor]).
   destruct (C [pB;pB;pD] _ _ eq_refl ltac:(lia)) as (a & b & E).
   exact (okS_okb _ _ _ E).
 - assert (F:NF (winX p m)) by (apply win_form;[exact D|repeat constructor]).
   assert (A:4*Tv (winX p m)=Tv (winX p m++[pD])).
   { rewrite Tv_app. change (4*Tv (winX p m)=Tv (winX p m)*4+0). lia. }
   rewrite A.
   assert (E:winX p m++[pD]=body p m [pB;pC;lin3k_phi.pA;pD]).
   { unfold winX. rewrite !body_tail,<-app_assoc. reflexivity. }
   destruct (C [pB;pC;lin3k_phi.pA;pD] _ _ eq_refl ltac:(lia)) as (a & b & O).
   rewrite <-E in O.
   destruct (winX p m) as [|x w];[discriminate|]. cbn [length] in L.
   change ((x::w)++[pD]) with ([x]++(w++[pD])).
   rewrite (lowW_eq (h+1) [x] (w++[pD])).
   + cbn [app okS] in O. destruct (okS (w++[pD])) as [[u v]|] eqn:B.
     * exact (okS_okb _ _ _ B).
     * destruct x;discriminate.
   + inversion F;subst. apply Forall_app. split;[assumption|repeat constructor].
   + rewrite length_app. cbn [length]. lia.
Qed.
End lin3e493_word.
