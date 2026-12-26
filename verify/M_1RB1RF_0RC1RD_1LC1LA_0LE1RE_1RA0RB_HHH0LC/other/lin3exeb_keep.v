From L3 Require lin3ex1_levels lin3ex6u_base lin3exeb_short lin3w48_c_y01h_level lin3x63_probe lin3xd0_level lin3xd0_onehundredseventeen.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3y01h_cap lin3exe_keep.
Local Open Scope nat_scope.
Theorem short_keep N r : lin3xd0_level.shortLineT N r=true -> lin3exeb_short.shortLineT N (conv r)=true.
Proof.
 intro H. unfold lin3xd0_level.shortLineT in H. unfold lin3exeb_short.shortLineT. destruct r as [R S M t Q u l].
 destruct S;try discriminate H. cbn [conv newS O.lR O.lS O.lM O.lT O.lQ O.lU O.lCut U.lS U.lQ] in *.
 rewrite lazy_and in H. destruct H as (B & H). rewrite lazy_and. split;[exact B|]. unfold lin3xd0_level.shortBase in H. repeat rewrite lazy_and in H.
 destruct H as (((((((A1 & A2) & A3) & A4) & A5) & A6) & A7) & G).
 unfold lin3xd0_level.rowsS in G. destruct (rows_keep _ _ _ _ _ _ _ _ _ _ (class_cap _ _ A2) (proj1 (O.quo_range _)) G) as (G1 & L).
 unfold lin3exeb_short.shortBase. repeat rewrite lazy_and.
 exact (conj (conj (conj (conj (conj (conj (conj A1 (class_keep _ _ A2 L)) A3) A4) A5) A6) A7) G1).
Qed.
Theorem short_step k r : 9<=k -> k mod 4=1 -> lin3exeb_short.shortLineT (k-4) r=true -> lin3ex1_levels.stepAt k.
Proof.
 intros K M T. destruct (lin3ex1_levels.shift k K) as (j & ->). unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 destruct (lin3exeb_short.short_level (5+j) r c d T Start Run En) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
Lemma old117 : lin3xd0_level.shortLineT 113 lin3x63_probe.r117=true.
Proof. rewrite <-lin3xd0_level.short_eq. exact lin3xd0_onehundredseventeen.table117. Qed.
Definition again117 := short_keep _ _ old117.
