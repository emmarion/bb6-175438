From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3r20_jumpc.
Import ListNotations.
From L3 Require Import lin3e485_slack.
Local Open Scope N_scope.
Local Open Scope bool_scope.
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
