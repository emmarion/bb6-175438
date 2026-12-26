From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
From L3 Require Import lin3e302_pure lin3h32_line.
Local Open Scope Z_scope.
Definition W2 ka : Z := factor (upperP ka) lam2*(wt 0*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma cf_coef u k : (k<=u)%nat -> coefAt u k=cfL lam3 u k*wt 0.
Proof.
 intro H. unfold coefAt,cfL. replace (wt (u-k)) with (wt (0+(u-k))) by (f_equal;lia). rewrite wt_add. ring.
Qed.
Lemma mass_bridge ka c v : massG (d3K ka 17 17 0) (W2 ka) c v <-> mass ka (c*wt 0) v.
Proof.
 unfold massG,massAt,W2. cbn [dlam dkap d3K]. rewrite <-lam3_T,<-(kap3K_T ka).
 generalize (vL lam3 (kap3K ka) v),(factor (upperP ka) lam2),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)),(wt 0).
 intros V F S0 w. replace (F*(c*w*S0)) with (c*(F*(w*S0))) by ring. tauto.
Qed.
