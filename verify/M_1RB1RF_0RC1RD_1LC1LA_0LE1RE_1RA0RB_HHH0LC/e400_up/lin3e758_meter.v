From L3 Require lin3b2_rle lin3e107_cfold lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_foldv lin3e213_train lin3e216_room lin3e608_fold lin3e683_rank lin3e714_reserve lin3e727_six lin3e757_bound lin3e757_scan lin3e758_cash lin3e758_cost lin3e758_law lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e136_foldv lin3e111_conv lin3e213_train lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e758_cost lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rank vmk vtrain vend lin3e126_foldz.vendV lin3e131_foldw.vfrzW lin3e133_foldv.vfrzV.
From L3 Require Import lin3e111_marg lin3e714_reserve lin3e727_six lin3e608_fold lin3e757_bound lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
From L3 Require Import lin3b2_rle lin3e758_law lin3e123_tg lin3e757_scan lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent cash delta expense.
Definition meter M s W G a :=
 (Z.of_nat (span s W G a)+delta s<=M+8192*cash s)%Z.
Lemma meter_start M s W G a :
 Rep s W G -> (Z.of_nat (span s W G a)<=M)%Z -> meter M s W G a.
Proof.
 intros V U. assert (A:valid s) by (exists W,G;exact V).
 pose proof (initial_cap _ A). pose proof (cash_pos s). unfold meter. lia.
Qed.
Lemma meter_move M s W G a t Y F v n :
 meter M s W G a -> expense s n t ->
 v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+n -> meter M t Y F v.
Proof. unfold meter,expense,span. intros H B E. rewrite E,Nat2Z.inj_add. lia. Qed.
Lemma meter_sweep M s W G a t Y F v xs :
 meter M s W G a -> Rep s W G -> vsweepV s xs=Some t ->
 v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+ilenV xs -> meter M t Y F v.
Proof.
 intros H A V. exact (meter_move _ _ _ _ _ _ _ _ _ _ H (sweep_cost s xs t (ex_intro _ W (ex_intro _ G A)) V)).
Qed.
Lemma meter_train M s W G a t Y F v gs :
 meter M s W G a -> Rep s W G -> vtrain s gs=Some t ->
 v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+tlenN gs -> meter M t Y F v.
Proof.
 intros H A V. exact (meter_move _ _ _ _ _ _ _ _ _ _ H (train_cost gs s t (ex_intro _ W (ex_intro _ G A)) V)).
Qed.
Lemma funded_low b f P q r s :
 (1<=b)%Z -> funding b f P q r s ->
 rank s=q+2 /\ (-4*p4 q<=delta s)%Z.
Proof.
 destruct s as [[[k hd] u] I]. intros B [(-> & _ & -> & _) (m & H & U)].
 assert (Z0:(0<=m)%Z).
 { assert (Y:(0<zl (initialK f,hd,q,I))%Z).
   { pose proof (p4_pos q). destruct hd;cbn [zl];lia. }
   assert (J:(0<=keep (initialK f) (p4 P))%Z) by
     (unfold keep;pose proof (p4_pos P);destruct (isV (initialK f));lia).
   nia. }
 split;[destruct f;reflexivity|]. cbn [delta snd].
 pose proof (p4_pos q). destruct hd as [|i [|j tail]];cbn [Mg] in H;try contradiction.
 - lia.
 - destruct H as [L H]. destruct i as [|[|i]];try lia.
Qed.
Definition tracked M n b f P q R c :=
 exists s W G t, funding b f P q 3 s /\ Rep s W G /\
 c=counted n s W G t (den R) /\ meter M s W G t.
Theorem release e M n b f P q R c :
 (1<=b)%Z -> q+16<=e -> (M<=p4 (e-7))%Z -> tracked M n b f P q R c ->
 cappedScan (p4 (e-6)) n b f P q R c.
Proof.
 intros B L U (s & W & G & t & H & A & E & X).
 exists s,W,G,t. refine (conj H (conj A (conj E _))).
 destruct (funded_low _ _ _ _ _ _ B H) as [D J].
 unfold meter,cash in X. rewrite D,p4_addZ in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite p4_addZ in Y.
 change (p4 2) with 16%Z in X. change (p4 9) with 262144%Z in Y.
 replace (e-6) with (S (e-7)) by lia. rewrite fourS. pose proof (p4_pos q). lia.
Qed.
