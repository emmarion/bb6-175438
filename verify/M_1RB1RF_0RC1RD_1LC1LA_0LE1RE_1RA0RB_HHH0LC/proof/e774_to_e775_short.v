(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e27_to_e28_merge e28_to_e272_landing.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_ready.
Import lin3r14_win lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb lin3e28_crit lin3e28_cert lin3e28_merge.
Local Open Scope N_scope.
Definition slope p h (T:N) :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ 4*N.of_nat (2*p+1)+7<=p4 h /\
 T mod 4=0 /\ (T/p4 h) mod 4<>3 /\ okW (lowW (4*T) (h+1)).
Definition ready p h T :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ 4*N.of_nat (2*p+1)+7<=p4 h /\
 T mod 4=0 /\ okW (lowW T (S p)) /\
 (T/p4 h) mod 4<>3 /\ okW (lowW (4*T) (h+1)).
Lemma first_ready p jw (T0 dm:N) :
 dm<p4 (S (S jw)) -> T0 mod p4 (S (S jw))=p4 (S (S jw))-dm ->
 mwin false p jw jw dm=true -> ready p jw T0.
Proof.
 intros Hdm Mod HW. destruct (window_start _ _ _ _ _ _ Hdm Mod HW) as (Hk0 & _ & Hp & Hsz & Hd4 & Hdx & Hwj & Ok).
 repeat (split;[assumption || (clear - Hp;lia)|]). exact Hwj.
Qed.
Lemma ready_slope p h x : ready p h x -> slope p h x.
Proof. unfold ready,slope. tauto. Qed.
Lemma slope_later p h t n M T x :
 slope p h x -> (1<=t)%nat -> (h<=n)%nat -> ClimbAt p (S p) x t n M T ->
 T mod 4=0 /\ okW (lowW T M).
Proof.
 intros (H & J & Size & Mod & Dig & W) T0 L C.
 split;[exact (climb_mod4 _ _ _ Mod _ _ _ _ C)|].
 destruct (Nat.lt_ge_cases t h) as [H0|H0].
 - exact (climb_W p (S p) h h 1 x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - J;lia) ltac:(clear - Size;lia) Mod Dig W t n M T C T0 H0).
 - exact (climb_D p (S p) h h x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - Size;lia) Mod t n M T C H0 L).
Qed.
End lin3e774_ready.

Module lin3e775_short.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb lin3e28_merge lin3e774_ready.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition complete h n M Y :=
 CL n M Y /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Lemma narrow_last p h t W M Y x :
 slope p h x -> ClimbAt p (S p) x t h W Y ->
 (h<t)%nat -> (h<M<=W)%nat -> Y<p4 (S M) -> complete h h M Y.
Proof.
 intros D A J L U. pose proof D as (H & S0 & B & X & Dig & _).
 destruct (climb_word p (S p) h h x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - S0;lia) ltac:(clear - S0;lia) X _ _ _ _ A J)
    as (u & Nu & E & V).
 destruct (slope_later p h t h W Y x D ltac:(clear - H J;lia) ltac:(clear;lia) A) as [Mod Ok].
 assert (K:okW (lowW Y M)) by exact (short_word W M Y (proj2 L) Ok).
 destruct (lowW_hi (M-S h) (S h) Y) as [w F]. replace (M-S h+S h)%nat with M in F by (clear - Dig L;lia).
 assert (R:lowW Y (S h)=[pB]++repeat pD h).
 { rewrite <-V. apply lowW_eq.
   - constructor;[reflexivity|]. apply Forall_forall. intros a H0. apply repeat_spec in H0. subst a. reflexivity.
   - cbn [length app]. rewrite repeat_length. reflexivity. }
 rewrite R in F. pose proof (NF_lowW Y M) as N0. rewrite F in N0.
 apply NF_app in N0. rewrite F in K.
 assert (Val:Tv (w++[pB]++repeat pD h)=Y).
 { rewrite <-F. pose proof (Tv_lowW Y M) as A0. rewrite Mod,N.mod_small in A0 by exact U. clear - A0 Dig;lia. }
 destruct h as [|r];[(clear - H;lia)|].
 destruct (cl_C r M w (proj1 N0) K ltac:(rewrite <-F;apply lowW_length)) as [C Z].
 rewrite Val in C,Z. split;[exact C|]. exists w. rewrite Nat.sub_1_r. exact (conj (proj1 N0) Z).
Qed.
Theorem narrow_rest p h x : slope p h x ->
 forall d t n W M Y, (n=h+d)%nat -> (1<=t)%nat -> ClimbAt p (S p) x t n W Y -> 8*p4 n<=15*Y ->
 (h<M<=W)%nat -> Y<p4 (S M) -> complete h n M Y.
Proof.
 intro D. pose proof D as (H & S0 & Size & Mod0 & Dig & _).
 induction d as [|d IH];intros t n W M Y E T A Low L U.
 - replace n with h in * by lia. pose proof (proj1 A).
   exact (narrow_last _ _ _ _ _ _ _ D A ltac:(lia) L U).
 - destruct n as [|n];[(clear - Dig E H;lia)|].
   destruct (climb_next _ _ _ _ _ _ _ A Low) as (K & B & Low1).
   assert (U1:4*Y-2*p4 (S n)<p4 (S (S M))) by (rewrite (pow4_S (S M));(clear - Dig U;lia)).
   destruct (IH (S t) n (S W) (S M) _ ltac:(clear - Dig E;lia) ltac:(clear - T;lia) B Low1 ltac:(clear - L;lia) U1) as [C Z].
   destruct (slope_later p h t (S n) W Y x D T ltac:(clear - E;lia) A) as [Mod Ok].
   destruct n as [|n];[(clear - Dig E H;lia)|]. split;[|exact Z].
   exact (conj Mod (conj U (conj (short_word W M Y (proj2 L) Ok) (conj K C)))).
Qed.
End lin3e775_short.
