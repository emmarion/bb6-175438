From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e9_unit lin3e12_cls lin3e12_unit2 lin3e12_cls3 lin3e12_unit3 lin3e15_psi lin3e15_ucls lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
Definition uc110 (b : ps) : ucl := mkU 1 [b] (outP b) 6 4.
Definition ucfz : ucl := mkU 3 [pB; pD; pDp] [pC; pB; pB; pDp] 102 100.
Definition ucz3 (y : ps) : ucl := mkU 3 [y; pD; pD; pD] [y; pD; pD; pD; pC] 15 12.
Definition allcls : list ucl := [uc110 pB; uc110 pD; ucfz; ucz3 lin3k_phi.pA; ucz3 pC].
Lemma allcls_uOK : forallb (fun c => uOK c && (ue c <=? 4096)) allcls = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Forall_snoc1 (U : list nat) (d : nat) : Forall (fun d => (d <= 1)%nat) U -> (d <= 1)%nat ->
  Forall (fun d => (d <= 1)%nat) (U ++ [d]).
Proof. intros H Hd. apply Forall_app. split; [exact H|]. constructor; [exact Hd|constructor]. Qed.
Lemma uc110_run b : b = pB \/ b = pD -> URun (uc110 b).
Proof.
  intros Hb l n x U rr Hn Hx HU. cbn [uc110 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdig b])).
  { apply Forall_snoc1; [exact HU|]. destruct Hb as [->| ->]; cbn; lia. }
  pose proof (c110_run l n x (U ++ [xdig b]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [b] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [1%nat; 0%nat])
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg (outP b) ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [0; 0; 0; 0]%nat)
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Lemma ucfz_run : URun ucfz.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucfz ub uvi uvo udc ue].
  destruct (cfz_run l n x U rr Hn Hx HU) as (t & _ & R & _).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucz3_run y : y = lin3k_phi.pA \/ y = pC -> URun (ucz3 y).
Proof.
  intros Hy l n x U rr Hn Hx HU. cbn [ucz3 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdy y])).
  { apply Forall_snoc1; [exact HU|]. destruct Hy as [->| ->]; cbn; lia. }
  destruct (cz3_run l n x (U ++ [xdy y]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD; pC] ++ [0%nat])
    with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Theorem allcls_ok : clsOK allcls.
Proof.
  intros c Hin. pose proof allcls_uOK as HB. rewrite forallb_forall in HB. specialize (HB c Hin).
  apply andb_prop in HB as [H1 H2]. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2|].
  cbn [allcls In] in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[]]]]]].
  - apply uc110_run. left. reflexivity.
  - apply uc110_run. right. reflexivity.
  - exact ucfz_run.
  - apply ucz3_run. left. reflexivity.
  - apply ucz3_run. right. reflexivity.
Qed.
Lemma bridge c P r u vN : r mod 4 = ub c -> RloG c P <= r -> (0 <= Y1 P r + uD c)%Z ->
  (Y1 P r + uD c < 2 * 4 ^ Z.of_nat (S P))%Z -> ((Y1 P r + uD c) mod 4 = 0)%Z ->
  lowW (Z.to_N (Y1 P r + uD c)) P = u ++ vN -> length vN = length (uvi c) -> Tv vN = Tv (uvi c) ->
  okG (u ++ uvi c) -> okG (u ++ uvo c) -> LandG c P r.
Proof.
  intros Hm Hlo H0 H2 H4 Ew Hl HT Hk1 Hk2.
  set (Yn := Z.to_N (Y1 P r + uD c)) in *.
  assert (EYn : Z.of_N Yn = (Y1 P r + uD c)%Z) by (unfold Yn; apply Z2N.id; exact H0).
  exists u, (4 ^ N.of_nat (S P) <=? Yn).
  apply (land_low c P r Yn u vN); try assumption.
  - apply N2Z.inj. rewrite N2Z.inj_mod, EYn. exact H4.
  - assert (E : Z.of_N (2 * 4 ^ N.of_nat (S P)) = (2 * 4 ^ Z.of_nat (S P))%Z)
      by (rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z; reflexivity).
    lia.
Qed.
Theorem LandP2_G P r : LandP2 P r -> LandG ucfz P r.
Proof.
  intros (Hm & Hlo & H0 & H2 & H4 & u & Ew & Hk1 & Hk2).
  assert (ED : uD ucfz = 4%Z) by reflexivity.
  apply (bridge ucfz P r u [pB; pD; pD]); rewrite ?ED; try assumption; try reflexivity.
  - unfold RloG, RloN2 in *. cbn [ucfz ub]. lia.
  - replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by lia. rewrite Z.mod_add by lia. exact H4.
  - exact (okW_okG _ Hk1).
  - exact (okW_okG _ Hk2).
Qed.
