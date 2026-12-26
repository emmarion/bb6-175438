From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e255_clock lin3e263_rule lin3e263_tick lin3e283_age lin3e283_scheme lin3e283_test lin3e287_level lin3e287_test lin3e288_table lin3e289_lower lin3e372_fresh lin3e372_split lin3e374_dates lin3e390_bits lin3e390_depth lin3e390_span lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e137_cnt lin3e221_loop lin3e228_loop lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e289_lower lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e263_tick lin3e372_fresh lin3e372_split lin3e287_level lin3e390_span lin3e390_bits lin3e390_depth.
Local Open Scope nat_scope.
Lemma raise_refusal d ds s t z Q top e :
 scheduled (d::ds) (s::t) z Q top ->
 appendRow (d::ds) e z Q<>[] ->
 forall x r, upT closedTop (d::ds) x r (s::t) []=None.
Proof.
 revert d s t z Q. induction ds as [|f ds IH];intros d s t z Q [A H] E x r.
 - destruct H as [-> _]. apply top_full.
   assert (F:fullAt Q=true) by (cbn [appendRow] in E;destruct (fullAt Q);[reflexivity|contradiction]).
   destruct (full_form _ _ _ A F) as (rs & G & g & gf & ->). exact I.
 - change ((if fullAt Q then appendRow (f::ds) e (over z) (age z Q) else [])<>[]) in E.
   destruct (fullAt Q) eqn:F;[|contradiction].
   destruct t as [|u t];[contradiction|].
   pose proof (IH f u t _ _ H E) as Ref.
   destruct (full_form _ _ _ A F) as (rs & G & g & gf & ->).
   remember (f::ds) as tail in Ref |- *.
   cbn [upT]. unfold upSd,upSP,upSF. cbv zeta.
   match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
     let ty:=type of car in unify ty (option (list Z * Z * Z)); destruct car as [[[rs1 y] v]|] end;
     [rewrite Ref|];reflexivity.
Qed.
Definition first_request ds e z Q q :=
 (forall i,i<q -> appendRow ds e z (Q+i)=[]) /\ appendRow ds e z (Q+q)<>[].
Definition at_request n irr l R ds A z Q top c :=
 let ka:=level n in let ss:=rows_at ds z Q (remB ka irr A Q) top in
 DatedBoth n irr l R ds A z Q top c /\
 refused ds ka (indexB irr A Q) (waitB irr A Q) ss.
Local Opaque rows_at scheduled TInv lin3e227_relay.balanceAt cntA outputB covers uniform TowD.
Theorem priced_request h n irr l R v x u y a b w A z Q top c j q E src :
 let ka:=level n in let D:=table_at ka v x u y a b w in
 let ds:=descriptors h D in let e:=D (S h) in
 2<=A -> TowD ds -> uniform h D -> synced h z Q q ->
 appendRow ds e z (Q+q)<>[] ->
 covers 0 h z Q q E -> (E+1<=35*Z.of_nat (q-1+j))%Z ->
 2<=j -> window ka (indexB irr A Q) (waitB irr A Q) (q-1+j) ->
 2*pairsB irr A (Q+q)<=cntA (S n) irr ->
 src -[tm]->+ c -> DatedBoth n irr l R ds A z Q top c ->
 first_request ds e z Q q /\
 exists dst,src -[tm]->+ dst /\
 at_request n irr l R ds A z (Q+q) (outputB h D ka irr z A Q top q) dst.
Proof.
 intros ka D ds e B T G S0 Out Budget Rate L W J Path Start.
 split;[exact (conj (fun i=>no_birth h D e z Q q i S0) Out)|].
 destruct (priced_depth h n irr l R v x u y a b w A z Q top c j q E src
   B T G S0 Budget Rate L W J Path Start) as (dst & Run & End).
 exists dst. split;[exact Run|]. split;[exact End|].
 fold ka. destruct End as [X U]. fold ka D ds in X,U.
 set (ss:=rows_at ds z (Q+q) (remB ka irr A (Q+q)) (outputB h D ka irr z A Q top q)) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 exact (raise_refusal (D 0) (row_tail h D) s t _ _ _ e X Out 0%Z _).
Qed.
