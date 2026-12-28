From L3 Require Import c6_to_z09_h2 e108_to_xv8_fall e134_to_i06_rear e137_to_e293_walk e21_to_e196_balance e227_to_e373_lift e35_to_e702_origin
 e37_to_e127_toti e478_to_e478_gen e478_to_f03_fits e83_to_e105_model e89_to_e493_accept e89_to_e701_range e94_to_e134_era e9_to_e16_pi.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e108_l1s lin3e705_trail lin3e705_end lin3h94_tail lin3e134_tok lin3e134_pat lin3e478_seed.
Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast
 lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3f01_tight lin3h94_tail lin3e134_tok lin3e134_pat lin3e108_l1b lin3e134_end lin3e478_ratio
 lin3e478_gen lin3e478_seed lin3e478_moves.
From Coq Require Import Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section HeadExact.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Notation p := (pK ka).
(* the first entry (m, o) of a checked schedule: o is what stands at that date, None for a full head, Some K for a lean one *)
Lemma head_read i m o ms :
  chkS (cqK ka) (2 * p + 2) (p + 6 - 4 * Z.of_nat i) (m + 2) ((m, o) :: ms) = true -> expOK i (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  (1 <= m)%nat /\ t < capK ka <= tokJ ka (i + 2) (m + 2) /\ trlOK ka (i + 2) (m + 1) (L6K ka) ms /\
  (o = None /\ t <= 14 \/
   exists K, o = Some K /\ (1 <= K < PK ka)%nat /\ (lin3e35_wok.hK ka <= K)%nat /\ 2 * 4 ^ Z.of_nat (S K) + 27 <= t <= 3 * (lin3e108_end.UKg K - Z.of_N (RloN K)) + 14).
Proof.
  intros H He t.
  cbn [chkS] in H. cbv zeta in H.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply oeq_ok in H5. apply negb_true_iff in H4.
  pose proof He as He'. unfold expOK in He'.
  assert (X2 : 0 <= expZ (i + 2) (m + 2)) by (unfold expZ; lia).
  assert (X3 : 0 <= expZ (i + 2) (m + 3)) by (unfold expZ; lia).
  assert (Ex : p + 6 - 4 * Z.of_nat i - 8 = p + 6 - 4 * Z.of_nat (i + 2)) by lia. rewrite Ex in *.
  assert (B2 : 5 * Y (i + 2) (m + 2) < A).
  { pose proof (crossB_s ka Hk (i + 2) (m + 2) X2) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 2)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat m) in E by (unfold xiZ; lia).
    replace (m + 2 - 2)%nat with m in E by lia. rewrite H3 in E. apply Z.ltb_lt in E. exact E. }
  assert (B3 : A <= 5 * Y (i + 2) (m + 3)).
  { pose proof (crossB_s ka Hk (i + 2) (m + 3) X3) as E. unfold crossB in E.
    replace (xiZ ka (i + 2) (m + 3)) with (p + 6 - 4 * Z.of_nat (i + 2) + 8 * Z.of_nat (m + 1)) in E by (unfold xiZ; lia).
    replace (m + 3 - 2)%nat with (m + 1)%nat in E by lia. rewrite H4 in E. apply Z.ltb_ge in E. exact E. }
  assert (EV : o = vdT ka (i + 2) (m + 3)).
  { rewrite (vdT_s ka Hk (i + 2) (m + 3) X3). rewrite H5. f_equal; [unfold xiZ; lia|lia]. }
  assert (Htl : trlOK ka (i + 2) (m + 1) (L6K ka) ms).
  { apply (chkS_ok ka Hk); [exact H7|unfold expOK; lia|lia]. }
  pose proof (proj2 (cross_Y ka Hk (i + 2) (m + 2) ltac:(lia) X2) B2) as Hcap.
  assert (Hlt : t < capK ka) by (pose proof (proj1 (cross_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3)) as Q; fold t in Q; lia).
  split; [exact H1|]. split; [exact (conj Hlt Hcap)|]. split; [exact Htl|]. rewrite EV.
  unfold vdT, fullB. destruct (Z.leb_spec (4 * A) (15 * Y (i + 2) (m + 3))) as [F|NF].
  - left. split; [reflexivity|]. apply (full_Y ka Hk (i + 2) (m + 3) ltac:(lia) X3). exact F.
  - right. destruct (lean_Y ka Hk (i + 2) (m + 3) ltac:(clear - H1;lia) X3 B3 NF) as (W1 & W2 & K1 & K2).
    set (K := Klean ka (i + 2) (m + 3)) in *. exists K. fold t in W1, W2.
    pose proof (p_big ka Hk) as Hp. pose proof (pK_big ka ltac:(lia)) as Hpk.
    assert (HK1 : (1 <= K)%nat) by (clear - H1 Hp K K1 K2;lia). pose proof (UKg_lo K HK1) as HU.
    split; [reflexivity|]. split; [split; [exact HK1|unfold PK, pK in *; lia]|].
    split; [unfold lin3e35_wok.hK; destruct (Nat.odd ka); (clear - H1 HK1 Hp Hpk K K1;lia)|]. split; [exact W1|unfold RloN; clear - W2 HU; lia].
Qed.
Lemma head_exact i m o ms Gx :
  chkS (cqK ka) (2 * p + 2) (p + 6 - 4 * Z.of_nat i) (m + 2) ((m, o) :: ms) = true ->
  expOK i (m + 2) -> (L6K ka <= Gx)%N ->
  (o = None \/ 4 * ((tokJ ka (i + 2) (m + 3) - 14) / 3) + 12 <= Z.of_N Gx) ->
  trlOK ka i (m + 1) Gx ((m, o) :: ms).
Proof.
  intros H He HG Room. destruct (head_read i m o ms H He) as (M & (_ & Hcap) & Htl & [(-> & F)|(K & -> & HK & Hh & W1 & W2)]).
  - cbn [trlOK]. split; [lia|]. split; [exact Hcap|]. split; [exact F|exact Htl].
  - destruct Room as [Room|Room]; [discriminate|]. cbn [trlOK]. split; [lia|]. split; [lia|]. split; [exact Hh|]. split; [lia|].
    split; [exact Hcap|]. split; [exact W1|]. split; [exact W2|]. split; [|exact Htl].
    replace (m + 1)%nat with (S m) by lia. rewrite lean_last by exact Hk. exact Room.
Qed.
End HeadExact.
Local Open Scope nat_scope.
Definition exactRoom k i t (g:N) :=
 (4*((tokJ k (i+2) (t+2)-14)/3)+12<=Z.of_N g)%Z.
Theorem exact_ready ka y b k i n g :
 3<=ka -> 1<=b<8 -> bracket (cqK ka) (start_at ka y) b ->
 firstCount ka y b k+1<=n -> firstRoom ka y b k n \/ exactRoom ka i n g ->
 (start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N [R|R] X E G;[exact (tight_ready ka y b k i n g K B H N R X E G)|].
 destruct (le_lt_dec (firstCount ka y b k+2) n) as [L|L].
 { exact (tight_ready ka y b k i n g K B H N (slack_room ka y b k n L) X E G). }
 destruct (all_schedules ka y b k B H) as (_ & _ & (tl & Eq) & C).
 fold (firstCount ka y b k) in Eq,C. set (m:=firstCount ka y b k) in *.
 assert (Nm:n=m+1) by lia. subst n.
 pose proof (C (m+2) (le_n _)) as Chk.
 replace (start_at ka y+8*Z.of_nat k+8)%Z with (pK ka+6-4*Z.of_nat i)%Z in Chk by lia.
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S. unfold plan. rewrite Eq in S |- *.
 unfold entry in S |- *. cbn [List.map fst] in S |- *.
 apply (head_exact ka K i m _ _ g S);[replace (m+2) with (m+1+1) by lia;exact E|exact G|].
 right. unfold exactRoom in R. replace (m+3) with (m+1+2) by lia. exact R.
Qed.
(* the first turn of the tail has room: its plan leaves two counts free, or the gap g pays the exact token *)
Definition tailRoom o n h i t g := headFitsO o n h t \/ exactRoom (level n) i t g.
Theorem cross_core o n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> tailRoom o n h i t g ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 unfold tailRoom,headFitsO in Fits. fold k in Fits. set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|]. replace (S v-1) with v in Fits by (clear;lia).
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (exact_ready k _ _ v i t g K B D J Fits H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by (clear - A L N m;lia).
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 pose proof (plan_length k (tailOffsetO o m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffsetO o m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAtO. fold m k i.
 replace (turnsLeftO o m h) with (S v) by (clear - A UU m;lia). replace (S v-1) with v by lia.
 exact End.
Qed.
