From L3 Require lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e22_climb.
Import ListNotations.
From L3 Require Import lin3e501_family.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
