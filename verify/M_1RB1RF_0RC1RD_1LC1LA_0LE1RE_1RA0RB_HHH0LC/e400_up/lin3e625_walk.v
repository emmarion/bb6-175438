From BusyCoq Require BB62 Helper.
From L3 Require lin3e51_wakef lin3w_wipe.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e9_inv lin3e9_ret lin3c9_glue lin3e25_body lin3e197_span lin3e624_vpaid lin3e621_exit lin3e101_root lin3r_round.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel6 (s t:side) : mk6 *> s=mk6 *> t -> s=t.
Proof. unfold mk6. cbn. intro H. now injection H. Qed.
Lemma V_walk o y l Bs v dst :
 exitForm (ls l (btoks Bs)) v (vTail o y) dst ->
 exists R R0 Us b, vTail o y=den R 0inf /\
 ge2 Us /\ (2<=b)%N /\ dst=Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^v *> den R 0inf.
Proof.
 intros [(tail & F & ->)| ->].
 - assert (D:Fin tail).
   { destruct o.
     - change (mk6 *> lin3e197_span.behind (S y) 0 0inf=mk6 *> tail) in F.
       apply cancel6 in F. rewrite <-F.
       unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
       apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity.
     - change (mk6 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr (S y)) 0inf)=mk6 *> tail) in F.
       apply cancel6 in F. rewrite <-F.
       apply (Fin_fzrest (S y) 0inf). exists (@nil run);reflexivity. }
   destruct D as [R0 D]. destruct (v_finite o y) as [R E].
   exists R,R0,[N.of_nat (v+2)],2%N. split;[exact E|].
   split;[repeat constructor;lia|]. split;[lia|]. split.
   + unfold Walk,lin3w_wipe.CHr. rewrite <-D,btoks_app,ls_app. change (btoks [N.of_nat (v+2)]) with [2;N.to_nat (N.of_nat (v+2))].
     rewrite Nat2N.id. reflexivity.
   + rewrite <-D,<-E,F. cbn [gapsR].
     replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia. reflexivity.
 - destruct (v_finite o y) as [R E].
   exists R,R,(@nil N), (N.of_nat (v+2)). split;[exact E|].
   split;[constructor|]. split;[lia|]. split.
   + unfold Walk,lin3w_wipe.CHr. rewrite E,Nat2N.id.
     pose proof (lin3r_round.rs_repP (S v) [] (den R 0inf)) as H. rewrite app_nil_r in H.
     rewrite H. replace (v+2) with (S (S v)) by lia. reflexivity.
   + replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia. reflexivity.
Qed.
