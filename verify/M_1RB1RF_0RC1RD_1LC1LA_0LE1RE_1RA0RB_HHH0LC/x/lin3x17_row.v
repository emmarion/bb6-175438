From L3 Require lin3e273_merge lin3e504_hist lin3e555_age lin3e596_base lin3e596_marker lin3h15_regular lin3h50_bridge lin3x17_hit lin3x17_mark.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e504_age lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e522_exact lin3h22_values lin3e41_fin lin3e302_pure lin3e42_fast lin3h32_line lin3e229_hit lin3e534_size.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3e581_paid lin3h32_rows lin3e39_inst.
Local Open Scope Z_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e503_direct lin3e522_exact lin3e516_origin.
Local Open Scope Z_scope.
Definition rowRect (e:ldat) (W:Z) (x:nat -> Z) (U K:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ (4<=dP e)%nat /\ 4<=dlam e /\ 0<=W /\
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) /\
 (forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) /\
 (forall u k b c d, (3*k<=2*u+2)%nat -> massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
   0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d)).
Lemma ladder_okR e W U K (Htest:forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v)
 u rs : forall k, ladderG e W u k rs -> (3*(k+length rs)<=2*u+5)%nat -> (u<=U)%nat -> (k+length rs<=S K)%nat -> Forall (okG e) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2 H3;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) H2 ltac:(lia))].
 exact (Htest u k a ltac:(lia) H2 ltac:(lia) A).
Qed.
Definition occurs (c:Z) : Prop := exists u k, (3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma occurs_wt u : occurs (lin3h22_values.wt u).
Proof.
 exists u,0%nat. split;[lia|]. unfold lin3h30_ladder.coefAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
Qed.
Lemma occurs_coef u k : (3*k<=2*u+2)%nat -> occurs (lin3h30_ladder.coefAt u k).
Proof. intro H. exists u,k. exact (conj H eq_refl). Qed.
Lemma occurs_mixed u : occurs (4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u).
Proof.
 exists (S u),1%nat. split;[lia|]. unfold lin3h30_ladder.coefAt. replace (S u-1)%nat with u by lia.
 pose proof (lin3h30_ladder.wt_add u 1) as A. replace (u+1)%nat with (S u) in A by lia. rewrite A.
 change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r. generalize (lin3h22_values.wt u). generalize lam3. clear. intros l w. unfold muL. ring.
Qed.
Lemma coef_cf u k : (k<=u)%nat -> lin3h30_ladder.coefAt u k=cfL lam3 u k*lin3h22_values.wt 0.
Proof. exact (lin3h32_rows.cf_coef u k). Qed.
Lemma mass_two ka u k v : (k<=u)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)) ->
 vL lam3 (kap3K ka) v=cfL lam3 u k*lin3h32_rows.W2 ka.
Proof.
 intros H M. rewrite M,(coef_cf u k H). unfold lin3h32_rows.W2.
 generalize (factor (upperP ka) lam2),(cfL lam3 u k),(lin3h22_values.wt 0),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
 clear. intros. ring.
Qed.
Theorem value_any {LINE_:Line} ka v c : (6<=ka)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (lin3h15_e504_hist.due ka 0)) ->
 occurs c -> lo3K ka<=v<=M3K ka ->
 upper_land (upstairs ka) (Z.to_N v) /\ merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K M (u & k & H & ->) B. destruct LINE_ as [|].
 - exact (lin3x17_mark.markerO ka u k v K H (mass_two ka u k v ltac:(lia) M) B).
 - assert (E:v=lin3e555_age.ageValue ka (u-k) k).
   { rewrite lin3h15_regular.due_regular in M. apply (lin3h50_bridge.vL_inj lam3 (kap3K ka)); [pose proof lam3_ge;lia|]. rewrite M,lin3e555_age.age_mass.
     rewrite (lin3e596_base.exact_initial ka K). rewrite triple_factor by lia. rewrite <-factor3. unfold lin3e516_origin.anchor. rewrite lin3e504_age.aged_mass.
     pose proof (lin3e504_hist.due_mass ka 2 0 K) as D. rewrite Nat.add_0_r in D. rewrite D.
     rewrite coef_cf by lia. unfold cfL,lin3h22_values.wt.
     change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite !Z.pow_1_r.
     generalize (factor (upperP ka) lam2),(muL lam3^Z.of_nat k),(lam3^Z.of_nat (u-k)),(muL lam2),(lam2^2),(vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)).
     clear. intros. ring. }
   rewrite E in *. exact (lin3e596_marker.marker_at_age ka (u-k) k K ltac:(lia) B).
Qed.
Theorem hit_two ka kc jc kk u k b c d : (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 u k) b -> massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 (S u) k) c ->
 0<=hitY (upstairs ka) b c d -> lin3e581_paid.accepts (upstairs ka) (hitY (upstairs ka) b c d).
Proof.
 intros K H Mb Mc Y0.
 destruct (lin3x17_hit.hitO ka u k b c d K H Mb Mc Y0) as [h W].
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate.
 change (2*S (upstairs ka)+2)%nat with (lin3e534_size.extent ka). rewrite W. reflexivity.
Qed.
