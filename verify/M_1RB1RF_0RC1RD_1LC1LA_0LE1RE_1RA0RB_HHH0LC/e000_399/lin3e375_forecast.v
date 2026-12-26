From L3 Require lin3e263_scheme.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e228_free lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e223_place lin3e229_facts lin3e38_up lin3e236_turns lin3e20_zone lin3e216_room lin3e230_fire lin3e230_cost lin3e236_back lin3e236_deposit lin3e237_value lin3e239_space lin3e257_budget lin3e257_div lin3e257_gate lin3e257_measured lin3e258_forecast lin3e283_test lin3e263_rule lin3e375_size lin3e257_exit lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque outR highLast thirdGap upperP.
Lemma issued_forecast ka i t st a h w :
 let d:=lowD ka w in let r:=balanceAt ka i t in
 3<=ka -> Aligned ka i t st -> issued ka i t st a h ->
 forecast d r (brief st)=(Z.of_nat h+toll3 ka)%Z.
Proof.
 intros d r K (I0 & F) (g & gf & rho & m & s & inc & E & Fire & _ & Gap).
 pose proof (scalar_exit d st r (root_ok ka _ _ _ K) I0 F) as C.
 change (highLast ka r st=outR d r (length (rsOf st))) in C.
 pose proof (proj2 (measured_data _ _ _ _ _ _ _ Fire)) as B.
 fold r in B. rewrite C in B.
 rewrite E.
 change ((thirdGap (upperP ka) gf-bill (upperP ka) (outR d r (length (rsOf st))) g/15)=
    Z.of_nat h+toll3 ka)%Z.
 unfold bill,upperCost,toll3,third,front3 in *. lia.
Qed.
Definition delayedGap ka i t st z :=
 let d:=lowD ka 3 in let r:=balanceAt ka i t in
 let price:=forecast d r (brief st) in
 (p4 z<=3*price /\ price<=168*p4 (front3 ka+front3 ka))%Z /\
 forall x y w mode Q, fullAt Q=true ->
 ~canPay [d] (d3K ka x y w) mode Q r (brief st).
Lemma seed_delay ka i t rs v a h z :
 let st:=triple ka i t rs v in
 let j:=thrice nextEight i in let u:=thrice twoExtra t in
 3<=ka -> z<=front3 ka+front3 ka -> (Z.of_nat v<=120*p4 z)%Z ->
 ready4 ka i t rs v -> issued ka j u st a h -> (p4 z<=3*Z.of_nat h)%Z ->
 delayedGap ka j u st z.
Proof.
 intros st j u K S0a Cap Ready O Low.
 pose proof (issued_upper _ _ _ _ _ _ _ K Ready O) as U.
 pose proof (proj1 (proj2 (proj2 (proj2 Ready)))) as Al.
 pose proof (issued_forecast _ _ _ _ _ _ 3 K Al O) as Eq. fold j u st in Eq.
 pose proof (toll3_range _ K).
 pose proof (compare_p4 _ _ S0a).
 pose proof (compare_p4 (upperP ka) (front3 ka+front3 ka) ltac:(unfold front3,Pnx;lia)).
 pose proof (compare_p4 (front3 ka) (front3 ka+front3 ka) ltac:(lia)).
 set (P:=forecast (lowD ka 3) (balanceAt ka j u) (brief st)).
 assert (Price:(p4 z<=3*P /\ P<=168*p4 (front3 ka+front3 ka))%Z)
   by (unfold P;rewrite Eq;lia).
 split;[exact Price|]. intros x y w mode Q Full. cbn [canPay lin3e263_scheme.valueAt]. rewrite Full.
 intros (_ & _ & _ & _ & Seed & _).
 exact (no_seed ka x y w P K (proj2 Price) Seed).
Qed.
