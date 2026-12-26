From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e772_index lin3e40_w4 lin3e38_lvl lin3e525_tick lin3e775_base lin3e775_seed lin3e775_contact lin3e775_clock.
Local Open Scope Z_scope.
Definition priceSeek p x := seek p (lowStart p x) (KR p-3*x+6).
Definition overPrice p x := 352*scale p<15*chargeAt p x.
Theorem price_drop k x a b :
 let P:=PL k 3 in let h:=(k+9)%nat in let G:=(sixGap P-8)%N in
 (3<=k)%nat -> x mod mZ h=c4h k -> overPrice P x -> contactData P x G a b ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt (P+(P-n)) n T v l rr.
Proof.
 intros P h G K R High C.
 destruct (low_contact k x a b K High C) as (E & U & B & I). fold P G in E,U,B,I.
 destruct (seed_shift k x 24 K R) as [D Good]. fold P h in D,Good.
 assert (J:clock P (lowStart P x) 0 P (lowAim P a G)).
 { rewrite E. apply first_clock. unfold lowStart. unfold overPrice in High. lia. }
 pose proof (proj1 D) as S0.
 pose proof (seek_run P h _ D Good P O P a b G J ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) B (proj1 (proj2 C)) ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. exact F.
Qed.
